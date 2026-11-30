import Zlib.Proof.Gzread.Look.InitAux
import Zlib.Proof.Gzread.Look.Top.Top15
import Zlib.Proof.Gzread.Look.Init2Pre
import Zlib.Proof.Gzread.Look.ResetRel
import Zlib.Proof.Gzread.Look.CopyChain
import Zlib.Proof.Gzread.Look.CopyVC
import Zlib.Proof.Gzread.Look.AvailThen

/-! # `gz_look`: the `size == 0` success join `GzrLookInitObl10` (`Zlib.Proof.GzreadLookInitOk`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_fresh_m0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mc : Mem} {os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 mc os) {b : BlockId} (hb : mc.blocks b = none) :
    (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
  have hbi := hlib.2.2
  refine ⟨?_, fun e => ?_⟩
  · cases h0 : m0.blocks b with
    | none => rfl
    | some blk0 =>
      by_cases he : b = os0.errnoBlk
      · obtain ⟨blk, hblk, _⟩ := hbi.errnoValid; rw [hbi.errnoBlkEq, ← he, hb] at hblk; cases hblk
      · have := hbi.roGlobals b (by rw [h0]; rfl) he; rw [hb, h0] at this; cases this
  · obtain ⟨blk, hblk, _⟩ := hbi.errnoValid; rw [hbi.errnoBlkEq, ← e, hb] at hblk; cases hblk

theorem gzr_size0_facts {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {w : Nat}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hs0 : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (hw : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "want" = some w) :
    gw.in? = none ∧ gw.out? = none ∧ gw.stream? = none ∧ 8 ≤ w ∧ w < 2 ^ 31 := by
  rcases h with ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0c, hread, hwrite⟩
  rw [hs0] at f3; cases f3
  rw [hw] at f4; cases f4
  obtain ⟨h1, h2, h3, _⟩ := hsz0c rfl
  exact ⟨h1, h2, h3, b3, b4⟩

theorem gzr_shl1_toNat {w : Nat} (h : w < 2 ^ 31) : ((BitVec.ofNat 32 w) <<< (1 : Nat)).toNat = 2 * w := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem gzr_initW_owned {gw : GzWitness} {ib ob : BlockId} {iw : InflateWitness}
    (hin : gw.in? = none) (hout : gw.out? = none) (hst : gw.stream? = none) (hwin : iw.win? = none) :
    (gzrInitW gw ib ob iw).ownedList = gw.ownedList ++ [ib, ob, iw.stBid] := by
  simp [GzWitness.ownedList, hin, hout, hst, GzWitness.streamOwnedList, InflateWitness.ownedList, hwin]

theorem gzr_lookInitObl10_of_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hhow0 : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 0)
    (hhave0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0) :
    GzrLookInitObl10 prog gEnv m0 os0 m os gw.gzBid := by
  intro wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo hr
  have hI := hstep.1.1
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hgzmem).2
  obtain ⟨gzb, hgzb, hgzk, _⟩ := hstep.2.1.2.1
  have hA0 := hA
  obtain ⟨hos4, _, hs4, hkeep4, hf1, hf2, hdist, _, hgz4, _⟩ := hA
  subst hos4
  rcases hf1 with h' | ⟨ib, ibk, e1, hibn, hib4, hibk, hibp, hibs⟩
  · exact absurd h' h1
  rcases hf2 with h' | ⟨ob, obk, e2, hobn, hob4, hobk, hobp, hobs⟩
  · exact absurd h' h2
  subst e1; subst e2
  have hio : ib ≠ ob := hdist ib ob rfl rfl
  obtain ⟨mA, hsA, hmA, hmA5, hz5⟩ := hS
  have hro : ROExt m5 (gzLookVerMem m5 hsz vb hle base) := (gzL_verStr_alloc (base := base) hle hsz).1
  generalize gzLookVerMem m5 hsz vb hle base = mV at hro hpo
  obtain ⟨⟨hos', hlib', sP, wb, sSz, vP, r', hargs, hret, hstkI, hcase⟩, sP2, mrI, mbI, alI, hhd, LE, htI, haI⟩ := hpo.1.1
  simp only [gzLookInit2Args, List.cons.injEq, and_true] at hargs
  obtain ⟨hsP, hwb, hvP, _⟩ := hargs
  subst hsP; cases hret
  obtain ⟨_, sb, soff, iw, hsp, hwin, hstN, _, hst0, hsterr, hisi, _, _, hacc2, hfld, _, _, hhead, hmsg,
    hpor, hframe, _⟩ := hcase.resolve_right (fun ⟨hr', _⟩ => hr' hr)
  have h136 : (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) = (136 : Int64) := by decide
  injection hsp with hsb hsoff
  subst hsb; subst hsoff
  try rw [h136] at hisi
  try rw [h136] at hacc2
  try rw [h136] at hfld
  try rw [h136] at hmsg
  try rw [h136] at hpor
  try rw [h136] at htI
  try rw [h136] at haI
  subst hos'
  -- witness facts at `m`
  obtain ⟨hin0, hout0, hstr0, hw8, hw31⟩ := gzr_size0_facts hstep.2.1 hs0 hw
  have hnd := hstep.2.1.1
  have hheap : ∀ b ∈ gw.ownedList, ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap := fun b hb => by
    obtain ⟨blk, h1, h2, _⟩ := hstep.2.1.owned_heap b hb; exact ⟨blk, h1, h2⟩
  have hw32 : wantN < 2 ^ 32 := by omega
  have hwN : (BitVec.ofNat 32 wantN).toNat = wantN := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw32
  -- blocks along the chain
  obtain ⟨g4, hg4, hg4m, hg4b⟩ := hgz4 gzb hgzb
  obtain ⟨gA, hgA, hgAm, _⟩ := hmA.2.2 g4 hg4
  obtain ⟨g5, hg5, hg5m, _⟩ := hmA5.2.2 gA hgA
  have hV : ∀ b blk, m5.blocks b = some blk → mV.blocks b = m5.blocks b :=
    fun b blk hb => hro.2.1 b (lt_nextBlock_of_some hb)
  have hgV : mV.blocks gw.gzBid = some g5 := (hV _ _ hg5).trans hg5
  have hstN' : mV.blocks iw.stBid = none := Option.isNone_iff_eq_none.mp hstN
  have hstgz : iw.stBid ≠ gw.gzBid := fun he => by rw [he, hgV] at hstN'; cases hstN'
  have hkF : ∀ b blk, mV.blocks b = some blk → b ≠ gw.gzBid → m'.blocks b = mV.blocks b := fun b blk hb hbg =>
    hframe.1 b (by rw [hb]; rfl) (fun hal => hal.elim hbg (fun he => by rw [he, hstN'] at hb; cases hb))
  have hchain : ∀ b blk, b ≠ gw.gzBid → m4.blocks b = some blk → m'.blocks b = some blk := fun b blk hbg hb => by
    have e5 : m5.blocks b = some blk := (hmA5.2.1 _ hbg).trans ((hmA.2.1 _ hbg).trans hb)
    exact (hkF b blk ((hV _ _ e5).trans e5) hbg).trans ((hV _ _ e5).trans e5)
  have hib' : m'.blocks ib = some ibk := hchain ib ibk (fun he => by rw [he, hgzb] at hibn; cases hibn) hib4
  have hob' : m'.blocks ob = some obk := hchain ob obk (fun he => by rw [he, hgzb] at hobn; cases hobn) hob4
  have hib5 : mV.blocks ib = some ibk := by
    have hbg : ib ≠ gw.gzBid := fun he => by rw [he, hgzb] at hibn; cases hibn
    have e5 : m5.blocks ib = some ibk := (hmA5.2.1 _ hbg).trans ((hmA.2.1 _ hbg).trans hib4)
    exact (hV _ _ e5).trans e5
  have hob5 : mV.blocks ob = some obk := by
    have hbg : ob ≠ gw.gzBid := fun he => by rw [he, hgzb] at hobn; cases hobn
    have e5 : m5.blocks ob = some obk := (hmA5.2.1 _ hbg).trans ((hmA.2.1 _ hbg).trans hob4)
    exact (hV _ _ e5).trans e5
  have hist : ib ≠ iw.stBid := fun he => by rw [he, hstN'] at hib5; cases hib5
  have host : ob ≠ iw.stBid := fun he => by rw [he, hstN'] at hob5; cases hob5
  have hstm : m.blocks iw.stBid = none := by
    cases hb : m.blocks iw.stBid with
    | none => rfl
    | some blk =>
      exfalso
      have e4 := hkeep4 _ hstgz (by rw [hb]; rfl)
      have e5 : m5.blocks iw.stBid = some blk := (hmA5.2.1 _ hstgz).trans ((hmA.2.1 _ hstgz).trans (e4.trans hb))
      rw [hV _ _ e5, e5] at hstN'; cases hstN'
  have hnotown : ∀ b, m.blocks b = none → b ∉ gw.ownedList := fun b hb hm => by
    obtain ⟨blk, h1, _⟩ := hheap b hm; rw [hb] at h1; cases h1
  have hkeepO : ∀ b, b ∈ gw.ownedList → b ≠ gw.gzBid → m'.blocks b = m.blocks b := fun b hb hbg => by
    obtain ⟨blk, h1, _⟩ := hheap b hb
    rw [hchain b blk hbg ((hkeep4 b hbg (by rw [h1]; rfl)).trans h1), h1]
  -- reads at `m'`
  obtain ⟨mC, hmC, hmCb⟩ := gzr_mut_of_bytes (lo := 48) (hi := 64)
    (fun blk hb => by rw [hgzb] at hb; cases hb; exact ⟨g4, hg4, hg4m, hg4b⟩) (by rw [hgzb]; rfl)
  obtain ⟨mB, hmB, hmBb⟩ := gzr_por_mut hpor (by decide)
  have hdec : (136 : Int64).toInt.toNat = 136 := by decide
  rw [hdec] at hmB
  have hR4 : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 →
      (∀ fd ∈ schema.fields, fd.name = fld → 44 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 40) →
      (∀ fd ∈ schema.fields, fd.name = fld → 248 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 136) →
      readField? prog.tags m' (.ptr gw.gzBid off) st fld = readField? prog.tags m4 (.ptr gw.gzBid off) st fld :=
    fun hty hc hok hoff hsm h2 h3 => by
      rw [← readField?_congr_block prog.tags hmBb, gzr_rf_mut hmB hgV hne hty hc hok hoff hsm h3,
        readField?_congr_block prog.tags ((hV _ _ hg5)), gzr_rf_mut hmA5 hgA hne hty hc hok hoff hsm h3,
        gzr_rf_mut hmA hg4 hne hty hc hok hoff hsm h2]
  have hR : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 →
      (∀ fd ∈ schema.fields, fd.name = fld → 64 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 48) →
      (∀ fd ∈ schema.fields, fd.name = fld → 44 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 40) →
      (∀ fd ∈ schema.fields, fd.name = fld → 248 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 136) →
      readField? prog.tags m' (.ptr gw.gzBid off) st fld = readField? prog.tags m (.ptr gw.gzBid off) st fld :=
    fun hty hc hok hoff hsm h1 h2 h3 => by
      rw [hR4 hty hc hok hoff hsm h2 h3, ← readField?_congr_block prog.tags hmCb,
        gzr_rf_mut hmC hgzb hne hty hc hok hoff hsm h1]
  have hFC := hI.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hsmallF : ∀ fd ∈ gzFileSchema.fields, fd.off + fd.sz ≤ 24 := by
    have hall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 24)) = true := by decide
    exact fun fd hmem => of_decide_eq_true (List.all_eq_true.mp hall fd hmem)
  have hGF : ∀ fld, readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := fun fld =>
    hR rfl hFC hFL (base := 0) (by decide) (by decide) (fun fd h _ => by have := hsmallF fd h; omega)
      (fun fd h _ => by have := hsmallF fd h; omega) (fun fd h _ => by have := hsmallF fd h; omega)
  have hGall : gzStateSchema.fields.all (fun f => f.name == "in" || f.name == "out" || f.name == "size" ||
      f.name == "strm" || decide ((64 ≤ f.off ∨ f.off + f.sz ≤ 48) ∧ (44 ≤ f.off ∨ f.off + f.sz ≤ 40) ∧
        (248 ≤ f.off ∨ f.off + f.sz ≤ 136))) = true := by
    decide
  have hGS : ∀ fld, fld ≠ "in" → fld ≠ "out" → fld ≠ "size" → fld ≠ "strm" →
      readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld h1 h2 h3 h4
    have hd : ∀ fd ∈ gzStateSchema.fields, fd.name = fld →
        (64 ≤ fd.off ∨ fd.off + fd.sz ≤ 48) ∧ (44 ≤ fd.off ∨ fd.off + fd.sz ≤ 40) ∧
          (248 ≤ fd.off ∨ fd.off + fd.sz ≤ 136) := by
      intro fd hmem hname
      have := List.all_eq_true.mp hGall fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with (((e | e) | e) | e) | e
      · exact absurd (hname.symm.trans e) h1
      · exact absurd (hname.symm.trans e) h2
      · exact absurd (hname.symm.trans e) h3
      · exact absurd (hname.symm.trans e) h4
      · exact e
    exact hR rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd a b => by have := (hd fd a b).1; omega) (fun fd a b => by have := (hd fd a b).2.1; omega)
      (fun fd a b => by have := (hd fd a b).2.2; omega)
  have hGall4 : gzStateSchema.fields.all (fun f => (f.name != "in" && f.name != "out") ||
      decide ((44 ≤ f.off ∨ f.off + f.sz ≤ 40) ∧ (248 ≤ f.off ∨ f.off + f.sz ≤ 136))) = true := by decide
  have hio4 : ∀ fld, fld = "in" ∨ fld = "out" →
      readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld hf
    have hd : ∀ fd ∈ gzStateSchema.fields, fd.name = fld →
        (44 ≤ fd.off ∨ fd.off + fd.sz ≤ 40) ∧ (248 ≤ fd.off ∨ fd.off + fd.sz ≤ 136) := by
      intro fd hmem hname
      have := List.all_eq_true.mp hGall4 fd hmem
      rw [hname] at this
      rcases hf with rfl | rfl <;> simpa using this
    exact hR4 rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd a b => by have := (hd fd a b).1; omega) (fun fd a b => by have := (hd fd a b).2; omega)
  have hinF : readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
    rw [hio4 "in" (Or.inl rfl)]
    exact gzL_structAt_readField? hs4 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  have houtF : readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "out" = some (.ptr ob 0) := by
    rw [hio4 "out" (Or.inr rfl)]
    exact gzL_structAt_readField? hs4 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  have hszF : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "size" = some wantN := by
    have hA' : readNatField? prog.tags mA (.ptr gw.gzBid 0) "gz_state" "size" = some wantN := by
      have := gzr_readNat_of_structAt_u32 (fld := "size") (w := BitVec.ofNat 32 wantN) hsA rfl (by gz_schema_field_tac)
        (by simp [FieldVals.set])
      rw [hwN] at this; exact this
    refine readNatField?_of_field_eq ?_ hA'
    have hall : gzStateSchema.fields.all (fun f => f.name != "size" || decide (248 ≤ f.off ∨ f.off + f.sz ≤ 136)) = true := by
      decide
    rw [← readField?_congr_block prog.tags hmBb, gzr_rf_mut hmB hgV hne rfl (gzStateSchemaComplete_of_init hI)
      (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide) (fun fd hmem hname => by
        have := List.all_eq_true.mp hall fd hmem; rw [hname] at this; simpa using this),
      readField?_congr_block prog.tags ((hV _ _ hg5)), gzr_rf_mut hmA5 hgA hne rfl (gzStateSchemaComplete_of_init hI)
      (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide) (fun fd hmem hname => by
        have := List.all_eq_true.mp hall fd hmem; rw [hname] at this; simpa using this)]
  have hni : readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some .null := by
    rw [hfld "next_in" (by simp), readField?_congr_block prog.tags (hV _ _ hg5)]
    exact gzL_structAt_readField? (fld := "next_in") hz5 rfl (by gz_schema_field_tac) (by simp)
  have hAI : readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    unfold readNatField?
    rw [hfld "avail_in" (by simp), readField?_congr_block prog.tags (hV _ _ hg5),
      gzL_structAt_readField? (v := .int .u32 (BitVec.ofInt 32 0)) hz5 rfl (by gz_schema_field_tac)
        (by simp [FieldVals.set])]
    rfl
  have hacc : StreamAccumulatorsInit prog.tags m' (.ptr gw.gzBid 136) := by
    injection hwb with _ hwb'
    subst hwb'
    exact hacc2 (by decide)
  have hgzm : ∀ blk, m.blocks gw.gzBid = some blk → ∃ blk', m'.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk' := by
    intro blk hb
    rw [hgzb] at hb; cases hb
    obtain ⟨gF, hgF, hgFm⟩ := hpor.1 g5 hgV
    obtain ⟨e1, e2, e3, e4, e5⟩ := hgFm
    obtain ⟨a1, a2, a3, a4, a5⟩ := hg5m
    obtain ⟨c1, c2, c3, c4, c5⟩ := hgAm
    obtain ⟨d1, d2, d3, d4, d5⟩ := hg4m
    exact ⟨gF, hgF, ⟨e1.trans (a1.trans (c1.trans d1)), e2.trans (a2.trans (c2.trans d2)),
      e3.trans (a3.trans (c3.trans d3)), e4.trans (a4.trans (c4.trans d4)), e5.trans (a5.trans (c5.trans d5))⟩⟩
  have hnd1 : (gzrInitW gw ib ob iw).ownedList.Nodup :=
    gzr_initW_nodup hnd hin0 hout0 hstr0 hwin (hnotown ib hibn) (hnotown ob hobn) (hnotown _ hstm) hio hist host
  have hobs' : 2 * wantN ≤ obk.size := by rw [hobs, gzr_shl1_toNat hw31]; exact Nat.le_refl _
  have hibs' : wantN ≤ ibk.size := by rw [hibs, hwN]; exact Nat.le_refl _
  have hinvF : ∀ tP, GzStateInvBase tP true true prog.tags gEnv m' (gzrInitW gw ib ob iw) := fun tP =>
    gzr_inv_after_init hstep.2.1 hstep.2.2.1 hs0 hw hnd1 hkeepO hgzm hib' hibk hibp hibs' ibk.alignPos hob' hobk hobp
      hobs' obk.alignPos hGS hGF hinF houtF hszF hni hAI hmsg hisi hacc hhead
  -- the composite local effect
  have hown1 := gzr_initW_owned (ib := ib) (ob := ob) hin0 hout0 hstr0 hwin
  have hmem1 : ∀ b, b ∈ gw.ownedList → b ∈ (gzrInitW gw ib ob iw).ownedList := fun b hb => by
    rw [hown1]; exact List.mem_append_left _ hb
  have hnew1 : ∀ b, b ∈ (gzrInitW gw ib ob iw).ownedList → b ∉ gw.ownedList → b = ib ∨ b = ob ∨ b = iw.stBid := by
    intro b hb hn
    rw [hown1] at hb
    rcases List.mem_append.mp hb with h | h
    · exact absurd h hn
    · simpa using h
  have hsP2 : sP2 = .ptr gw.gzBid 136 := by simp [gzLookInit2Args] at hhd; rw [← hhd]
  subst hsP2
  have E1 := gzr_alloc_osEff hA0 (by rw [hgzb]; rfl) hne
  have E3 := (E1.step_range_mem (lo := 40) (hi := 64) hmA (by rw [hg4]; rfl) (by simp) (Nat.le_refl _) (by omega)).step_range_mem
    (lo := 136) (hi := 248) hmA5 (by rw [hgA]; rfl) (by simp) (Nat.le_refl _) (Nat.le_refl _)
  have E5 := (E3.step_roExt_gen hro).trans LE.to_osLocalEffect
  have hTI : ∀ b, (TouchesBlock mrI b ∨ mbI b) → b = gw.gzBid := fun b h => by
    have := htI b h; simp [PtrBlock] at this; exact this.symm
  have hTM : ∀ b, TouchesBlock ([(gw.gzBid, 40, 64), (gw.gzBid, 136, 248)] ++ mrI) b ∨
      (False ∨ mbI b ∨ ((m.blocks b).isNone = true ∧ (b = ib ∨ b = ob))) →
      b = gw.gzBid ∨ (m.blocks b = none ∧ (b = ib ∨ b = ob)) := by
    rintro b (⟨x, hx, hxb⟩ | (h | h | ⟨hN, h⟩))
    · rcases List.mem_append.mp hx with hx | hx
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> exact Or.inl hxb.symm
      · exact Or.inl (hTI b (Or.inl ⟨x, hx, hxb⟩))
    · exact h.elim
    · exact Or.inl (hTI b (Or.inr h))
    · exact Or.inr ⟨Option.isNone_iff_eq_none.mp hN, h⟩
  have E := gzAv_osEff_congr
    (a2 := fun b => b ∈ (gzrInitW gw ib ob iw).ownedList ∧ b ∉ gw.ownedList)
    (f2 := fun b => b ∈ gw.ownedList ∧ b ∉ (gzrInitW gw ib ob iw).ownedList) (fun _ => Iff.rfl)
    (fun b => ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> exact h.elim, fun h => absurd (hmem1 b h.1) h.2⟩)
    (E5.mono (mb2 := fun b => False ∨ mbI b ∨ ((m.blocks b).isNone = true ∧ (b = ib ∨ b = ob)))
      (a2 := fun b => b ∈ (gzrInitW gw ib ob iw).ownedList ∧ b ∉ gw.ownedList)
      (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (by
        rintro b (⟨(rfl | rfl), _⟩ | ha)
        · exact ⟨by rw [hown1]; simp, hnotown _ hibn⟩
        · exact ⟨by rw [hown1]; simp, hnotown _ hobn⟩
        · obtain ⟨_, _, _, sb', soff', iw', hsp', hisi', hb⟩ := haI b ha
          try rw [← hsp'] at hisi'
          have e := InflateStateInv.gzr_witness_unique hisi hisi'
          subst e; subst hb
          exact ⟨by rw [hown1]; simp, hnotown _ hstm⟩))
  have hmodeF : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 :=
    readIntField?_of_field_eq (hGS "mode" (by decide) (by decide) (by decide) (by decide)) hstep.2.2.1
  have hNE : ∀ b, (m.blocks b).isSome = true → b ∉ gw.ownedList → b ∉ (gzrInitW gw ib ob iw).ownedList := by
    intro b hs hn h'
    rcases hnew1 b h' hn with rfl | rfl | rfl
    · rw [hibn] at hs; cases hs
    · rw [hobn] at hs; cases hs
    · rw [hstm] at hs; cases hs
  have F : FrozenGzReadStepPost prog gEnv m0 os0 m os' gw (fun _ => False) m' os' (gzrInitW gw ib ob iw) := by
    refine ⟨⟨hlib', rfl, rfl, rfl, hinvF false, hmodeF, fun b hb => ?_, fun b hb hn => ?_, fun b hs => ?_,
      fun b hs => Or.inl hs, ?_, ?_, OSLocalEffect.to_noHeapLeak E (fun b h => h.1),
      fun size hs hp hmd old ho mb hmb => by rw [hmsg] at hmb; cases hmb⟩, _, _, E, fun b hb => ?_⟩
    · by_cases hbo : b ∈ gw.ownedList
      · exact hstep.2.2.2.1 b hbo
      · rcases hnew1 b hb hbo with rfl | rfl | rfl
        · exact gzr_fresh_m0 hstep.1 hibn
        · exact gzr_fresh_m0 hstep.1 hobn
        · exact ⟨hst0, hsterr⟩
    · rcases hnew1 b hb hn with rfl | rfl | rfl
      · rw [hibn]; rfl
      · rw [hobn]; rfl
      · rw [hstm]; rfl
    · obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstep.2.2.2.2.1 b hs
      have hS : (m.blocks b).isSome = true := by rw [hblk]; rfl
      have hT := fun ht => (hTM b ht).elim (fun e => h1 (e ▸ hgzmem)) (fun ⟨hn, _⟩ => by rw [hblk] at hn; cases hn)
      refine ⟨hNE b hS h1, h2, h3, blk, ?_, hk, hpm⟩
      exact (E.2.2.2.2.1 b hS (fun ht => hT (Or.inl ht)) (fun hm => hT (Or.inr hm)) (fun hf => h1 hf.1) h3
        (fun _ => rfl)).trans hblk
    · refine OSLocalEffect.to_framePreserved E (fun b hs hna => ?_) (fun b _ hna ha => hna (Or.inr (Or.inl ha.1)))
      have hT := fun ht => (hTM b ht).elim (fun e => hna (Or.inl (e ▸ hgzmem)))
        (fun ⟨hn, _⟩ => by rw [hn] at hs; cases hs)
      exact ⟨fun ht => hT (Or.inl ht), fun hm => hT (Or.inr hm), fun hf => hna (Or.inl hf.1),
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))), fun _ => rfl⟩
    · refine OSLocalEffect.to_stackPostPreserved_lib hstep.1 E rfl (fun b blk hb hk => ?_)
      have hT : ∀ _ht : Unit, ¬ (TouchesBlock ([(gw.gzBid, 40, 64), (gw.gzBid, 136, 248)] ++ mrI) b ∨
          (False ∨ mbI b ∨ ((m.blocks b).isNone = true ∧ (b = ib ∨ b = ob)))) := fun ht => by
        intro hx; clear ht
        rcases hTM b hx with e | ⟨hn, _⟩
        · subst e; obtain ⟨g, hg, hgk⟩ := hheap _ hgzmem; rw [hg] at hb; cases hb; rw [hgk] at hk; cases hk
        · rw [hn] at hb; cases hb
      exact ⟨fun ht => hT () (Or.inl ht), fun hm => hT () (Or.inr hm)⟩
    · rcases hTM b hb with e | ⟨_, h⟩
      · exact Or.inl (e ▸ hgzmem)
      · exact Or.inr (Or.inl (by rw [hown1]; rcases h with rfl | rfl <;> simp))
  have hhow' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "how" = some 0 :=
    readIntField?_of_field_eq (hGS "how" (by decide) (by decide) (by decide) (by decide)) hhow0
  have hhave' : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 :=
    readNatField?_of_field_eq (hGF "have") hhave0
  refine ⟨gzrInitW gw ib ob iw, rfl, ⟨gzrInitW gw ib ob iw, rfl, gzr_stepPre_of_post F.1, hhow', hhave'⟩,
    ⟨wantN, hszF, by omega⟩, fun gw' hgz' hst' => ?_⟩
  have e := GzStateInvBase.gzr_witness_unique hst'.2.1 hstep.2.1 hgz' hst'.2.2.1
  subst e
  exact ⟨F, fun _ => hinvF true, by unfold readIntField?; rw [hGF "pos"],
    by unfold readIntField?; rw [hGS "skip" (by decide) (by decide) (by decide) (by decide)], hhave', hAI, rfl, hs0⟩

end Zlib.Proof.Gzread
