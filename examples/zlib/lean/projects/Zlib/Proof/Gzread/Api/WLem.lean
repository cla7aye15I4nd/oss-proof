import Zlib.Proof.Gzread.Base
import Zlib.Proof.Core.LocalLift
import Zlib.Proof.Gzlib.Core

/-! # Generic invariant lemmas used by the read-side bridges (`Zlib.Proof.GzreadApiWLem`)

Copies (renamed `gzraW_`) of `GzwriteApi.gzwa_inflate_congr_x`, `gzwa_gz_congr_x` (`GzwriteApiCongr`),
`gzwa_stream_untouched_x`, `gzwa_nodup_replace` (`GzwriteApiInv`) and `gzwa_msg_live` (`GzwriteApiInv2`), so that the
read side does not import the in-flight write side. -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000


private theorem gzraW_InflateWitness_mem_ownedList_of_streamOwned {iw : InflateWitness}
    (b : BlockId) (hb : b ∈ iw.ownedList) :
    b ∈ GzWitness.streamOwnedList (some (.inl iw)) := hb

private theorem gzraW_DeflateWitness_mem_ownedList_of_streamOwned {dw : DeflateWitness}
    (b : BlockId) (hb : b ∈ dw.ownedList) :
    b ∈ GzWitness.streamOwnedList (some (.inr dw)) := hb

theorem gzraW_inflate_congr_x {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {strmPtr : Val} {iw : InflateWitness} {sb : BlockId} {soff : Int64} {x : BlockId}
    (hptr : strmPtr = .ptr sb soff)
    (hpres : ∀ b, b ∈ iw.ownedList → m2.blocks b = m1.blocks b)
    (hsa : readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
           readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
           readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
           readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque")
    (hroG : ∀ b blk, m1.blocks b = some blk → blk.kind = .global → blk.perm = .ro → b ≠ x → m2.blocks b = m1.blocks b)
    (hxl : ∀ b, gEnv.lookup "lenfix" = some (b, codeConstTy.array (some 512)) → b ≠ x)
    (hxd : ∀ b, gEnv.lookup "distfix" = some (b, codeConstTy.array (some 32)) → b ≠ x)
    (h : InflateStateInv tags gEnv m1 strmPtr iw) :
    InflateStateInv tags gEnv m2 strmPtr iw := by
  subst hptr
  have hst : m2.blocks iw.stBid = m1.blocks iw.stBid := hpres iw.stBid (by simp [InflateWitness.ownedList])
  rcases h with ⟨hh, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm, hmode, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, hnext, hcodes, hmodes⟩
  refine ⟨hh.congr_blocks hst, hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsa.1]; exact hs_st
  · rw [hsa.2.1]; exact hs_za
  · rw [hsa.2.2.1]; exact hs_zf
  · rw [hsa.2.2.2]; exact hs_op
  · rw [readField?_congr_block tags hst]; exact hstrm
  · simpa [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] using hmode
  · simpa [readIntField?_congr_block tags hst] using hlast
  · simpa [readIntField?_congr_block tags hst] using hwrap
  · simpa [readIntField?_congr_block tags hst] using hreqw
  · simpa [readIntField?_congr_block tags hst] using hhd
  · simpa [readIntField?_congr_block tags hst] using hfl
  · simpa [readNatField?_congr_block tags hst] using hdm
  · simpa [readNatField?_congr_block tags hst] using hck
  · simpa [readNatField?_congr_block tags hst] using htot
  · simpa [readField?_congr_block tags hst] using hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, hmd, hrb_b, hwb_b, hrw_b, hw_b, hm_b, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrb_b, hwb_b, hrw_b, hw_b, hm_b, ?_⟩
    · rw [readNatField?_congr_block tags hst]; exact hrb
    · rw [readNatField?_congr_block tags hst]; exact hwb
    · rw [readNatField?_congr_block tags hst]; exact hws
    · rw [readNatField?_congr_block tags hst]; exact hwh
    · rw [readNatField?_congr_block tags hst]; exact hwn
    · rw [readIntField?_congr_block tags hst]; exact hwr
    · rw [readIntField?_congr_block tags hst]; exact hrwr
    · rw [readNatField?_congr_block tags hst]; exact hmd
    · cases hw_eq : iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        simpa [hw_eq, readField?_congr_block tags hst] using hmatch
      | some winb =>
        rw [hw_eq] at hmatch
        have hwin_blk : m2.blocks winb = m1.blocks winb :=
          hpres winb (by simp [InflateWitness.ownedList, hw_eq])
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        refine ⟨h1, h2, ?_, wblk, hwin_blk ▸ hmb, rest⟩
        rw [readField?_congr_block tags hst]; exact hwf
  · rcases hsc with ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      h1, h2, h2b, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
    refine ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws, ?_⟩
    simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst]
    exact ⟨h1, h2, h2b, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
  · simpa [readField?_congr_block tags hst] using hnext
  · rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
    refine ⟨lc, dc, ?_, ?_, ?_⟩
    · rw [readField?_congr_block tags hst]; exact hlc
    · rw [readField?_congr_block tags hst]; exact hdc
    · rcases hcds with ⟨rfl, doff, rfl, hdoff⟩ |
        ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf, hm_lf, hk_lf, hp_lf, rfl, hlu_df, hm_df, hk_df, hp_df, rfl⟩
      · exact Or.inl ⟨rfl, doff, rfl, hdoff⟩
      · exact Or.inr ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf,
          (hroG b_lf blk_lf hm_lf hk_lf hp_lf (hxl _ hlu_lf)).symm ▸ hm_lf, hk_lf, hp_lf, rfl, hlu_df,
          (hroG b_df blk_df hm_df hk_df hp_df (hxd _ hlu_df)).symm ▸ hm_df, hk_df, hp_df, rfl⟩
  · intro mode hmd
    rw [readNatField?_congr_block tags hst] at hmd
    obtain ⟨hm1, hm2, hm3⟩ := hmodes mode hmd
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      rcases hm1 hm with ⟨nc, nl, nd, hv, h1, h2, h3, h4, b1, b2, b3, b4, b5, b6, hord⟩
      refine ⟨nc, nl, nd, hv, ?_, ?_, ?_, ?_, b1, b2, b3, b4, b5, b6, ?_⟩
      · rw [readNatField?_congr_block tags hst]; exact h1
      · rw [readNatField?_congr_block tags hst]; exact h2
      · rw [readNatField?_congr_block tags hst]; exact h3
      · rw [readNatField?_congr_block tags hst]; exact h4
      · intro j hj
        rcases hord j hj with ⟨v, hrv, hvle⟩
        exact ⟨v, by rw [readVal_eq_of_blocks_eq tags hst]; exact hrv, hvle⟩
    · intro hm
      rcases hm2 hm with ⟨nl, nd, hv, lb, cnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, htab, hcnt, hdc98, hlens⟩
      refine ⟨nl, nd, hv, lb, cnt, ?_, ?_, ?_, ?_, h5, h6, h7, h8, h9, h10, ?_, hcnt, ?_, ?_⟩
      · rw [readNatField?_congr_block tags hst]; exact h1
      · rw [readNatField?_congr_block tags hst]; exact h2
      · rw [readNatField?_congr_block tags hst]; exact h3
      · rw [readNatField?_congr_block tags hst]; exact h4
      · exact htab.congr_block rfl hst
      · rw [readField?_congr_block tags hst]; exact hdc98
      · intro i hi
        rcases hlens i hi with ⟨v, hrv, hle⟩
        exact ⟨v, by rw [readVal_eq_of_blocks_eq tags hst]; exact hrv, hle⟩
    · intro hm
      rcases hm3 hm with ⟨lc, dc, lb, db, len_, off_, ex, ws, bk,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, hlb, hdb, ⟨lcnt, hlct, hlptr⟩, ⟨dcnt, hdct, hdlay⟩, pm1, pm2, pm3, pm4⟩
      refine ⟨lc, dc, lb, db, len_, off_, ex, ws, bk,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlb, hdb, ?_, ?_, pm1, pm2, pm3, pm4⟩
      · rw [readField?_congr_block tags hst]; exact h1
      · rw [readField?_congr_block tags hst]; exact h2
      · rw [readNatField?_congr_block tags hst]; exact h3
      · rw [readNatField?_congr_block tags hst]; exact h4
      · rw [readNatField?_congr_block tags hst]; exact h5
      · rw [readNatField?_congr_block tags hst]; exact h6
      · rw [readNatField?_congr_block tags hst]; exact h7
      · rw [readNatField?_congr_block tags hst]; exact h8
      · rw [readIntField?_congr_block tags hst]; exact h9
      · refine ⟨lcnt, ?_, hlptr⟩
        rcases hcodes with ⟨lc', _, hlc', _, hcds⟩
        rw [hlc'] at h1; cases h1
        rcases hcds with ⟨rfl, _⟩ | ⟨b_lf, blk_lf, _, _, hlu_lf, hm_lf, hk_lf, hp_lf, rfl, _⟩
        · exact hlct.congr_block rfl hst
        · exact hlct.congr_block rfl (hroG b_lf blk_lf hm_lf hk_lf hp_lf (hxl _ hlu_lf))
      · refine ⟨dcnt, ?_, hdlay⟩
        rcases hcodes with ⟨_, dc', _, hdc', hcds⟩
        rw [hdc'] at h2; cases h2
        rcases hcds with ⟨_, doff, rfl, _⟩ | ⟨_, _, b_df, blk_df, _, _, _, _, _, hlu_df, hm_df, hk_df, hp_df, rfl⟩
        · exact hdct.congr_block rfl hst
        · exact hdct.congr_block rfl (hroG b_df blk_df hm_df hk_df hp_df (hxd _ hlu_df))


theorem gzraW_gz_congr_x {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env}
    {m1 m2 : Mem} {gw : GzWitness}
    (hpres : ∀ b, b ∈ gw.ownedList → m2.blocks b = m1.blocks b)
    {x : BlockId}
    (hroG : ∀ b blk, m1.blocks b = some blk → blk.kind = .global → blk.perm = .ro → b ≠ x → m2.blocks b = m1.blocks b)
    (hxl : ∀ b, gEnv.lookup "lenfix" = some (b, codeConstTy.array (some 512)) → b ≠ x)
    (hxd : ∀ b, gEnv.lookup "distfix" = some (b, codeConstTy.array (some 32)) → b ≠ x)
    (hmx : ∀ size, readNatField? tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some size → 0 < size →
      readIntField? tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      ∀ mb, readField? tags m1 (.ptr gw.gzBid 136) "z_stream_s" "msg" = some (.ptr mb 0) → mb ≠ x)
    (h : GzStateInvBase tP cX cI tags gEnv m1 gw) :
    GzStateInvBase tP cX cI tags gEnv m2 gw := by
  have hgz : m2.blocks gw.gzBid = m1.blocks gw.gzBid :=
    hpres gw.gzBid (by simp [GzWitness.ownedList])
  have hpa : m2.blocks gw.pathBid = m1.blocks gw.pathBid :=
    hpres gw.pathBid (by simp [GzWitness.ownedList])
  rcases h with ⟨hnodup, hgz_blk, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, hrest⟩
  refine ⟨hnodup, hgz_blk.congr_blocks hgz, ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str, ?_⟩, ?_, ?_⟩
  · rw [readField?_congr_block tags hgz]; exact hp_fld
  · cases hmw : gw.msg? with
    | none =>
      rw [hmw] at hmsg
      rw [readField?_congr_block tags hgz]; exact hmsg
    | some mb =>
      rw [hmw] at hmsg
      have hmb : m2.blocks mb = m1.blocks mb := hpres mb (by simp [GzWitness.ownedList, hmw])
      rcases hmsg with ⟨mlen, hm_blk, hm_str, hm_fld⟩
      exact ⟨mlen, hm_blk.congr_blocks hmb, strlenAt_congr_block hmb hm_str,
        by rw [readField?_congr_block tags hgz]; exact hm_fld⟩
  · rcases hrest with ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
    refine ⟨mode, fd, size, want, direct, again, past, level,
      strategy, skip, err, xHave, xPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (simp only [readIntField?_congr_block tags hgz, readNatField?_congr_block tags hgz]; assumption)
    · intro hr
      rcases hread hr with ⟨d1, inBid, outBid, iw, inBlk, outBlk,
        hinw, houtw, hstrw, hin_b, hin_k, hin_p, hin_sz, hin_al, hin_f,
        hout_b, hout_k, hout_p, hout_sz, hout_al, hout_f, hinf, hacc, hhd, hsm, hnin, hrx⟩
      have hin_eq : m2.blocks inBid = m1.blocks inBid :=
        hpres inBid (by simp [GzWitness.ownedList, hinw])
      have hout_eq : m2.blocks outBid = m1.blocks outBid :=
        hpres outBid (by simp [GzWitness.ownedList, houtw])
      have hst_eq : m2.blocks iw.stBid = m1.blocks iw.stBid := by
        apply hpres
        simp only [GzWitness.ownedList, hstrw, List.mem_append]
        exact Or.inr (gzraW_InflateWitness_mem_ownedList_of_streamOwned iw.stBid
          (by simp [InflateWitness.ownedList]))
      refine ⟨d1, inBid, outBid, iw, inBlk, outBlk, hinw, houtw, hstrw,
        hin_eq ▸ hin_b, hin_k, hin_p, hin_sz, hin_al, ?_,
        hout_eq ▸ hout_b, hout_k, hout_p, hout_sz, hout_al, ?_, ?_, hacc.congr_block hgz, ?_, ?_, ?_, ?_⟩
      · rw [readField?_congr_block tags hgz]; exact hin_f
      · rw [readField?_congr_block tags hgz]; exact hout_f
      · refine gzraW_inflate_congr_x rfl ?_ ?_ hroG hxl hxd hinf
        · intro b hb
          apply hpres
          simp only [GzWitness.ownedList, hstrw, List.mem_append]
          exact Or.inr hb
        · exact ⟨readField?_congr_block tags hgz, readField?_congr_block tags hgz,
            readField?_congr_block tags hgz, readField?_congr_block tags hgz⟩
      · rw [readField?_congr_block tags hst_eq]; exact hhd
      · rcases hsm with ⟨smsg, hsmsg, hsmsg_p⟩
        refine ⟨smsg, by rw [readField?_congr_block tags hgz]; exact hsmsg, ?_⟩
        rcases hsmsg_p with rfl | ⟨mb, mblk, rfl, hm_mb, hmk, hmp, mlen, hml⟩
        · exact Or.inl rfl
        · have heqm := hroG mb mblk hm_mb hmk hmp (hmx size f3 hr.1 (hr.2 ▸ f1) mb hsmsg)
          exact Or.inr ⟨mb, mblk, rfl, heqm.symm ▸ hm_mb, hmk, hmp, mlen,
            strlenAt_congr_block heqm hml⟩
      · rcases hnin with ⟨ni, avi, hni, havi, hc⟩
        refine ⟨ni, avi, ?_, ?_, hc⟩
        · rw [readField?_congr_block tags hgz]; exact hni
        · rw [readNatField?_congr_block tags hgz]; exact havi
      · intro hx
        rcases hrx hx with ⟨hxh1, hxh2⟩
        refine ⟨hxh1, ?_⟩
        rcases hxh2 with rfl | ⟨xo, hxn, hxo1, hxo2⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨xo, ?_, hxo1, hxo2⟩
          rw [readField?_congr_block tags hgz]; exact hxn
    · intro hw
      rcases hwrite hw with ⟨hd1, hxh, inBid, inBlk, hinw, hin_b, hin_k, hin_p, hin_sz, hin_al, hin_f, hnin, hd_1, hd_0⟩
      have hin_eq : m2.blocks inBid = m1.blocks inBid :=
        hpres inBid (by simp [GzWitness.ownedList, hinw])
      refine ⟨hd1, hxh, inBid, inBlk, hinw, hin_eq ▸ hin_b, hin_k, hin_p, hin_sz, hin_al, ?_, ?_, hd_1, ?_⟩
      · rw [readField?_congr_block tags hgz]; exact hin_f
      · intro hi
        rcases hnin hi with ⟨ni, avi, hni, havi, hc⟩
        refine ⟨ni, avi, ?_, ?_, hc⟩
        · rw [readField?_congr_block tags hgz]; exact hni
        · rw [readNatField?_congr_block tags hgz]; exact havi
      · intro hd0
        rcases hd_0 hd0 with ⟨outBid, dw, outBlk, xOff, outOff, avOut,
          houtw, hstrw, hout_b, hout_k, hout_p, hout_sz, hout_al, hout_f,
          hdef, hgzhd0, ⟨wrap0, hwrap0, hwne0⟩, hacc, hxn, hno, havo, hle, heqsz, hbytes, hslk_d⟩
        have hout_eq : m2.blocks outBid = m1.blocks outBid :=
          hpres outBid (by simp [GzWitness.ownedList, houtw])
        have hst_dw_eq : m2.blocks dw.stBid = m1.blocks dw.stBid := by
          apply hpres
          simp only [GzWitness.ownedList, hstrw, List.mem_append]
          exact Or.inr (gzraW_DeflateWitness_mem_ownedList_of_streamOwned dw.stBid
            (by simp [DeflateWitness.ownedList]))
        refine ⟨outBid, dw, outBlk, xOff, outOff, avOut, houtw, hstrw,
          hout_eq ▸ hout_b, hout_k, hout_p, hout_sz, hout_al, ?_, ?_,
          by rw [readField?_congr_block tags hst_dw_eq]; exact hgzhd0,
          ⟨wrap0, by rw [readIntField?_congr_block tags hst_dw_eq]; exact hwrap0, hwne0⟩,
          hacc.congr_block hgz, ?_, ?_, ?_, hle, heqsz, hbytes, hslk_d.congr_block hst_dw_eq⟩
        · rw [readField?_congr_block tags hgz]; exact hout_f
        · refine hdef.congr_blocks ?_ ?_
          · intro b hb
            apply hpres
            simp only [GzWitness.ownedList, hstrw, List.mem_append]
            exact Or.inr hb
          · exact ⟨readField?_congr_block tags hgz, readField?_congr_block tags hgz,
              readField?_congr_block tags hgz, readField?_congr_block tags hgz,
              readField?_congr_block tags hgz⟩
        · rw [readField?_congr_block tags hgz]; exact hxn
        · rw [readField?_congr_block tags hgz]; exact hno
        · rw [readNatField?_congr_block tags hgz]; exact havo



private theorem gzraW_preservesBlockMeta {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb a f)
    {b : BlockId} (hnf : ¬ f b)
    (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) :
    PreservesBlockMeta m m' b := by
  intro blk hb
  by_cases hne : b = os.errnoBlk
  · subst hne
    obtain ⟨eblk', he', hmeta, _⟩ := heff.2.2.2.2.2.2.1 blk hb hnf hse
    exact ⟨eblk', he', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
  · by_cases htm : TouchesBlock mr b ∨ mb b
    · obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.2.2.1 b blk hb hne htm hnf hse
      exact ⟨blk', hb', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
    · have hnot := not_or.mp htm
      have heq := OSLocalEffect.blocks_eq_of_isSome heff (by simp [hb]) hnot.1 hnot.2 hnf hne hse
      exact ⟨blk, heq.trans hb, rfl, rfl, rfl, rfl, rfl⟩


/-- `StreamStateInv` of an untouched stream across an `OSLocalEffect`, read-only globals preserved except `x`. -/
theorem gzraW_stream_untouched_x {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop} {x : BlockId}
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {p : BlockId × StreamWit} (hp : StreamStateInv tags gEnv m p.1 p.2.kind p.2)
    (hp_not_own : ¬ (p.1 ∈ p.2.ownedList))
    (hsb : ¬ TouchesBlock mr p.1 ∧ ¬ mb p.1 ∧ ¬ freed p.1 ∧ p.1 ≠ os.errnoBlk ∧
      (os.strerrorBlk = some p.1 → os'.strerrorBlk = os.strerrorBlk))
    (hown : ∀ b ∈ p.2.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
      (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk))
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → b ≠ x →
      m'.blocks b = m.blocks b)
    (hxl : ∀ b, gEnv.lookup "lenfix" = some (b, codeConstTy.array (some 512)) → b ≠ x)
    (hxd : ∀ b, gEnv.lookup "distfix" = some (b, codeConstTy.array (some 32)) → b ≠ x)
    (hwin_ib : ∀ ibw, p.2 = .inflateBack ibw →
      ¬ freed ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk)) :
    StreamStateInv tags gEnv m' p.1 p.2.kind p.2 := by
  have hst_some : (m.blocks p.1).isSome = true := by
    have hne : p.1 ≠ p.2.stBid := fun heq => hp_not_own (heq ▸ p.2.stBid_mem_ownedList)
    have hst_f : readField? tags m (.ptr p.1 0) "z_stream_s" "state" = some (.ptr p.2.stBid 0) :=
      hp.state_eq
    cases hsb_b : m.blocks p.1 with
    | some _ => rfl
    | none =>
      exfalso
      unfold readField? Sem.readVal at hst_f
      dsimp only [bind, Option.bind] at hst_f
      cases hlay : fieldLayout? tags (.structTy "z_stream_s") "state" with
      | none => simp [hlay] at hst_f
      | some fl =>
        simp only [hlay] at hst_f
        cases hu : fl.2.unqual <;> simp [hu, hsb_b, Mem.readBytes, CTy.intKind?, CTy.unqual] at hst_f
        exact absurd hst_f.1 hne
  have hsb_eq : m'.blocks p.1 = m.blocks p.1 :=
    OSLocalEffect.blocks_eq_of_isSome heff hst_some hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1 hsb.2.2.2.2
  have hpres_own : ∀ b ∈ p.2.ownedList, m'.blocks b = m.blocks b := by
    intro b hb
    obtain ⟨blk, hbm, _, _⟩ := hp.owned_heap b hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := hown b hb
    exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5
  have hsa :
      readField? tags m' (.ptr p.1 0) "z_stream_s" "state" =
        readField? tags m (.ptr p.1 0) "z_stream_s" "state" ∧
      readField? tags m' (.ptr p.1 0) "z_stream_s" "zalloc" =
        readField? tags m (.ptr p.1 0) "z_stream_s" "zalloc" ∧
      readField? tags m' (.ptr p.1 0) "z_stream_s" "zfree" =
        readField? tags m (.ptr p.1 0) "z_stream_s" "zfree" ∧
      readField? tags m' (.ptr p.1 0) "z_stream_s" "opaque" =
        readField? tags m (.ptr p.1 0) "z_stream_s" "opaque" :=
    ⟨readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq⟩
  rcases p with ⟨sb, sw⟩
  cases sw with
  | deflate dw =>
    refine ⟨DeflateStateInv.congr_blocks hpres_own
      ⟨hsa.1, hsa.2.1, hsa.2.2.1, hsa.2.2.2, readField?_congr_block tags hsb_eq⟩ hp.1, ?_⟩
    obtain ⟨dt, hdt⟩ := hp.2.1
    exact ⟨⟨dt, by rw [readIntField?_congr_block tags hsb_eq]; exact hdt⟩,
      hp.2.2.congr_block (hpres_own dw.stBid (by simp [StreamWit.ownedList, DeflateWitness.ownedList]))⟩
  | inflate iw =>
    exact gzraW_inflate_congr_x rfl hpres_own hsa hroG hxl hxd hp
  | inflateBack ibw =>
    dsimp only [StreamStateInv, StreamWit.kind] at hp ⊢
    obtain ⟨hnf_w, hse_w⟩ := hwin_ib ibw rfl
    have hwin_m : Writable m (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits) :=
      hp.2.2.2.2.2.1
    have hwin' : Writable m' (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits) :=
      (gzraW_preservesBlockMeta heff hnf_w hse_w).writable hwin_m
    exact InflateBackInv.congr_blocks
      (hpres_own ibw.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList]))
      hwin' hsa hp

/-- Replacing one sublist of a duplicate-free concatenation by a duplicate-free list whose new elements avoid the
rest. -/
theorem gzraW_nodup_replace {α : Type} {S L1 G G' L2 : List α}
    (hnd : (S ++ (L1 ++ (G ++ L2))).Nodup) (hG' : G'.Nodup)
    (hnew : ∀ x ∈ G', x ∉ G → x ∉ S ∧ x ∉ L1 ∧ x ∉ L2) :
    (S ++ (L1 ++ (G' ++ L2))).Nodup := by
  rw [List.nodup_append] at hnd ⊢
  obtain ⟨hS, h1, hd1⟩ := hnd
  rw [List.nodup_append] at h1 ⊢
  obtain ⟨hL1, h2, hd2⟩ := h1
  rw [List.nodup_append] at h2 ⊢
  obtain ⟨hG, hL2, hd3⟩ := h2
  have hmem : ∀ x ∈ G', x ∈ G ∨ (x ∉ S ∧ x ∉ L1 ∧ x ∉ L2) := fun x hx => by
    by_cases hg : x ∈ G
    · exact Or.inl hg
    · exact Or.inr (hnew x hx hg)
  refine ⟨hS, ⟨hL1, ⟨hG', hL2, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
  · rcases hmem a ha with hg | ⟨_, _, hn⟩
    · exact hd3 a hg b hb
    · exact fun h => hn (h ▸ hb)
  · rcases List.mem_append.mp hb with hb | hb
    · rcases hmem b hb with hg | ⟨_, hn, _⟩
      · exact hd2 a ha b (List.mem_append_left _ hg)
      · exact fun h => hn (h ▸ ha)
    · exact hd2 a ha b (List.mem_append_right _ hb)
  · rcases List.mem_append.mp hb with hb | hb
    · exact hd1 a ha b (List.mem_append_left _ hb)
    · rcases List.mem_append.mp hb with hb | hb
      · rcases hmem b hb with hg | ⟨hn, _, _⟩
        · exact hd1 a ha b (List.mem_append_right _ (List.mem_append_left _ hg))
        · exact fun h => hn (h ▸ ha)
      · exact hd1 a ha b (List.mem_append_right _ (List.mem_append_right _ hb))


/-- `strm.msg` of a read handle with buffers points to a block live in `m`. -/
theorem gzraW_msg_live {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hg : GzStateInv tags gEnv m gw) {size : Nat}
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some size) (hpos : 0 < size)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) {mb : BlockId}
    (hmsg : readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "msg" = some (.ptr mb 0)) :
    (m.blocks mb).isSome = true := by
  rcases hg with ⟨_, _, _, _, hrest⟩
  rcases hrest with ⟨mode, fd, size', want, direct, again, past, level,
      strategy, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  rw [hsz] at f3; cases f3
  rw [hmode] at f1; cases f1
  obtain ⟨_, inBid, outBid, iw, inBlk, outBlk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsm, _, _⟩ :=
    hread ⟨hpos, rfl⟩
  obtain ⟨smsg, hsmsg, hp⟩ := hsm
  rw [hmsg] at hsmsg; cases hsmsg
  rcases hp with h | ⟨mb', mblk, h, hm, _⟩
  · cases h
  · cases h; simp [hm]

end Zlib.Proof.GzreadApi
