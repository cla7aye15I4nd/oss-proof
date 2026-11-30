import Zlib.Proof.Deflate.Init.Init2Seg6c
import Zlib.Proof.Deflate.Init.Init2Seg7b

/-!
# `deflateInit2_` segments 6b + success assembly (`Zlib.Proof.DeflateInit2Seg7c`): `DI2Tail9`
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem d7_keep_blk {m m' : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)} {mb al : BlockId → Prop}
    {b : BlockId} {blk : Block}
    (h : LocalEffect m m' os os mr mb al (fun _ => False)) (hb : m.blocks b = some blk)
    (hnt : ¬ TouchesBlock mr b) (hnm : ¬ mb b) : m'.blocks b = some blk :=
  (h.2.2.1 b (by simp [hb]) hnt hnm id).trans hb

theorem d7_nt2 {sb st b : BlockId} {a a' c c' : Nat} (h1 : b ≠ sb) (h2 : b ≠ st) :
    ¬ TouchesBlock [(sb, a, a'), (st, c, c')] b := by
  rintro ⟨r, hr, hb⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · exact h1 hb.symm
  · exact h2 hb.symm

theorem d7_nt0 {b : BlockId} : ¬ TouchesBlock [] b := fun ⟨_, hr, _⟩ => by cases hr

theorem d7_i64 : ∀ n : Nat, n ≤ 16 → Int64.ofInt ((2 : Int) ^ n) = Int64.ofNat (2 ^ n) := by decide

theorem d7_oc32 (v : BitVec 32) : ofIntCast IntKind.u32 (valIntNum IntKind.u32 v) = .int .u32 v := by
  simp [ofIntCast, valIntNum, IntKind.signed]

theorem d7_me : ofIntCast IntKind.u8 (valIntNum IntKind.u8 (BitVec.ofInt IntKind.u8.bits 8)) =
    .int .u8 (BitVec.ofNat 8 8) := by decide

theorem d7_total {m mi mF : Mem} {os : OSState} {sb stBid : BlockId} {soff : Int64} {A Bm : BlockId → Prop}
    (hL : LocalEffect m mi os os [(sb, soff.toInt.toNat, soff.toInt.toNat + zStreamSchema.size),
      (stBid, (0 : Int64).toInt.toNat, (0 : Int64).toInt.toNat + internalStateSchema.size)]
      (fun _ => False) A (fun _ => False))
    (hd : LocalEffect mi mF os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] Bm
      (fun _ => False) (fun _ => False))
    (hA : ∀ b, A b → Bm b) (hBm : ∀ b, Bm b → m.blocks b = none) (d1 : m.blocks stBid = none) :
    LocalEffect m mF os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) Bm (fun _ => False) := by
  refine d5_norm (hL.trans hd) ?_ ?_ ?_ ?_ ?_
  · rintro b (h | h | ⟨hn, _⟩) hsm
    · exact h
    · rw [hBm b h] at hsm; cases hsm
    · revert hn hsm; cases m.blocks b <;> simp
  · rintro b (⟨ha, _⟩ | h)
    · exact hA b ha
    · exact h.elim
  · intro b; simp
  · intro b i hs ⟨r, hr, h1⟩
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨_, List.mem_cons_self .., by rw [← d5_zs]; exact h1⟩
      · obtain ⟨hb, _⟩ := h1; dsimp only at hb; subst hb; rw [d1] at hs; cases hs
    · exact ⟨r, h, h1⟩
  · intro b hs ⟨r, hr, h1⟩
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨_, List.mem_cons_self .., h1⟩
      · dsimp only at h1; subst h1; rw [d1] at hs; cases hs
    · exact ⟨r, h, h1⟩

theorem d7_dw_eq {tags : TypeEnv} {m : Mem} {p : Val} {dw dw' : DeflateWitness}
    (h1 : DeflateAllocInv tags m p dw) (h2 : DeflateAllocInv tags m p dw') : dw = dw' := by
  obtain ⟨_, ⟨hst1, _⟩, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw1, _, hp1, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh1, _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, hpb1, _⟩, _⟩ := h1
  obtain ⟨_, ⟨hst2, _⟩, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw2, _, hp2, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh2, _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, hpb2, _⟩, _⟩ := h2
  have e1 := Option.some.inj (hst1.symm.trans hst2); injection e1 with e1
  have ew := Option.some.inj (hw1.symm.trans (e1 ▸ hw2)); injection ew with ew
  have ep := Option.some.inj (hp1.symm.trans (e1 ▸ hp2)); injection ep with ep
  have eh := Option.some.inj (hh1.symm.trans (e1 ▸ hh2)); injection eh with eh
  have eb := Option.some.inj (hpb1.symm.trans (e1 ▸ hpb2)); injection eb with eb
  cases dw; cases dw'
  simp only at e1 ew ep eh eb
  subst e1 ew ep eh eb
  rfl

theorem di2Tail9_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DI2Tail9 h userExt := by
  intro m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk
    mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz owin opv ohd pbk q5 hlib hvstr htc hm0_sb hsb_ne hop1 heff hfq
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 hfw shw hfp shp hfh shh shx hfb shz zzz
    nw np nh sq5 zq5
  cases owin with
  | none => exact absurd rfl nw
  | some wbk =>
  cases opv with
  | none => exact absurd rfl np
  | some pvk =>
  cases ohd with
  | none => exact absurd rfl nh
  | some hdk =>
  subst hhsv
  have hok := internalStateLayoutOK_of_init h
  have hcomp := zStreamSchemaComplete_of_init h
  have e7 : (ml.toInt + 7).toNat = ml.toInt.toNat + 7 := by omega
  have hn6 : (ml.toInt + 6).toNat ≤ 16 := by omega
  have k3 := d5_step_sh (d5_can_init m2 os _) sh3.eff
  have k4 := d5_step_al k3 hfw
  have k5 := d5_step_sh k4.1 shw.eff
  have k6 := d5_step_al k5 hfp
  have k7 := d5_step_sh k6.1 shp.eff
  have k8 := d5_step_al k7 hfh
  have k9 := d5_step_sh k8.1 shx.eff
  have k10 := d5_step_al k9 hfb
  have k11 := d5_step_sh k10.1 sq5.eff
  have LEm := d5_from_m heff k11
  have hlibq := LocalEffect.to_libGlobalsOk hlib LEm (fun b hb _ => ⟨d5_nt hm0_sb d2 hb, id, id⟩)
  have d1' : m.blocks stBid = none := Option.isNone_iff_eq_none.mp d1
  -- buffers are fresh w.r.t. `m`
  have hA_m : ∀ b, (((((fun _ => False) b ∨ optPtr (some wbk) = .ptr b 0) ∨ optPtr (some pvk) = .ptr b 0) ∨
      optPtr (some hdk) = .ptr b 0) ∨ optPtr (some pbk) = .ptr b 0) → m.blocks b = none :=
    fun b hb => d5_none_of heff (k11.2.2 b hb)
  have hwm := hA_m wbk (by simp [optPtr])
  have hpm := hA_m pvk (by simp [optPtr])
  have hhm := hA_m hdk (by simp [optPtr])
  have hbm := hA_m pbk (by simp [optPtr])
  -- unpack the four allocations
  rcases hfw with ⟨hh0, _⟩ | ⟨b1, wblk, hb1, hw_n, _, hw_s, hw_k, hw_p, hw_sz, hw_al, hw_ba, hw_le, _⟩
  · simp [optPtr] at hh0
  simp only [optPtr, Val.ptr.injEq, and_true] at hb1; subst hb1
  rcases hfp with ⟨hh0, _⟩ | ⟨b1, pblk, hb1, hp_n, _, hp_s, hp_k, hp_p, hp_sz, hp_al, hp_ba, hp_le, hp_un⟩
  · simp [optPtr] at hh0
  simp only [optPtr, Val.ptr.injEq, and_true] at hb1; subst hb1
  rcases hfh with ⟨hh0, _⟩ | ⟨b1, hblk, hb1, hh_n, _, hh_s, hh_k, hh_p, hh_sz, hh_al, hh_ba, hh_le, _⟩
  · simp [optPtr] at hh0
  simp only [optPtr, Val.ptr.injEq, and_true] at hb1; subst hb1
  rcases hfb with ⟨hh0, _⟩ | ⟨b1, bblk, hb1, hb_n, _, hb_s, hb_k, hb_p, hb_sz, hb_al, _, hb_le, _⟩
  · simp [optPtr] at hh0
  simp only [optPtr, Val.ptr.injEq, and_true] at hb1; subst hb1
  -- distinctness from the struct blocks
  have ne_of : ∀ {mm : Mem} {x y : BlockId}, mm.blocks x = none → (∃ blk, mm.blocks y = some blk) → x ≠ y := by
    intro mm x y hx ⟨blk, hy⟩ e; subst e; rw [hx] at hy; cases hy
  have cell1 : ∀ {mI mm : Mem} {v1 v2 : FieldVals} {w1 w2 : List String},
      SymHeap2 prog.tags mI os mm os sb soff zStreamSchema v1 w1 stBid 0 internalStateSchema v2 w2 (fun _ => False) →
      (∃ blk, mm.blocks sb = some blk) ∧ (∃ blk, mm.blocks stBid = some blk) := by
    intro mI mm v1 v2 w1 w2 sh
    obtain ⟨b1, h1, _⟩ := sh.s1.cell
    obtain ⟨b2, h2, _⟩ := sh.s2.cell
    exact ⟨⟨b1, h1⟩, ⟨b2, h2⟩⟩
  have w_sb := ne_of hw_n (cell1 sh3).1
  have w_st := ne_of hw_n (cell1 sh3).2
  have w2 := d7_keep_blk shw.eff hw_s (d7_nt2 w_sb w_st) id
  have p_sb := ne_of hp_n (cell1 shw).1
  have p_st := ne_of hp_n (cell1 shw).2
  have p_w := ne_of hp_n ⟨_, w2⟩
  have w3 := d7_keep_blk hp_le w2 d7_nt0 id
  have w4 := d7_keep_blk shp.eff w3 (d7_nt2 w_sb w_st) id
  have p2 := d7_keep_blk shp.eff hp_s (d7_nt2 p_sb p_st) id
  have h_sb := ne_of hh_n (cell1 shp).1
  have h_st := ne_of hh_n (cell1 shp).2
  have h_w := ne_of hh_n ⟨_, w4⟩
  have h_p := ne_of hh_n ⟨_, p2⟩
  have w5 := d7_keep_blk hh_le w4 d7_nt0 id
  have p3 := d7_keep_blk hh_le p2 d7_nt0 id
  have w6 := d7_keep_blk shx.eff w5 (d7_nt2 w_sb w_st) id
  have p4 := d7_keep_blk shx.eff p3 (d7_nt2 p_sb p_st) id
  have h2' := d7_keep_blk shx.eff hh_s (d7_nt2 h_sb h_st) id
  have b_sb := ne_of hb_n (cell1 shx).1
  have b_st := ne_of hb_n (cell1 shx).2
  have b_w := ne_of hb_n ⟨_, w6⟩
  have b_p := ne_of hb_n ⟨_, p4⟩
  have b_h := ne_of hb_n ⟨_, h2'⟩
  have w7 := d7_keep_blk hb_le w6 d7_nt0 id
  have p5 := d7_keep_blk hb_le p4 d7_nt0 id
  have h3' := d7_keep_blk hb_le h2' d7_nt0 id
  have wq := d7_keep_blk sq5.eff w7 (d7_nt2 w_sb w_st) id
  have pq := d7_keep_blk sq5.eff p5 (d7_nt2 p_sb p_st) id
  have hq := d7_keep_blk sq5.eff h3' (d7_nt2 h_sb h_st) id
  have bq := d7_keep_blk sq5.eff hb_s (d7_nt2 b_sb b_st) id
  -- the state block
  obtain ⟨sblk, hsbq, hzb⟩ := zq5
  obtain ⟨sblk', hsb', hmeta⟩ := d5_keep k11.1 d5
  rw [hsbq] at hsb'; cases hsb'
  -- normal forms of the final field values
  rw [c3, d7_i64 _ hn6, e7] at sq5
  simp only [d7_oc32, d3_Lw, d7_me, optPtr] at sq5
  have hwr : -2 ≤ wr.toInt ∧ wr.toInt ≤ 2 := by
    rw [c10]; split
    · omega
    · split <;> omega
  have hai : DeflateAllocInv prog.tags q5 (.ptr sb soff) ⟨stBid, wbk, pvk, hdk, pbk⟩ :=
    d7_allocInv (wbn := wb'.toInt.toNat) (hbn := ml.toInt.toNat + 7) (hsh := (ml.toInt.toNat + 7 + 2) / 3)
      (lbe := (ml.toInt + 6).toNat) (wr := wr) (lv := lv') (sg := st) (op := op1)
      (hok := hok) (hs1 := sq5.s1) (hs2 := sq5.s2)
      (hV1st := by simp only [di2Vals2]; vc_field_vals_tac)
      (hV1za := by simp only [di2Vals2]; vc_field_vals_tac)
      (hV1zf := by simp only [di2Vals2]; vc_field_vals_tac)
      (hV1op := by simp only [di2Vals2]; vc_field_vals_tac) (hop := hop1)
      (vStrm := by simp only [d3Vals]; vc_field_vals_tac)
      (vStatus := by simp only [d3Vals]; vc_field_vals_tac)
      (vWrap := by simp only [d3Vals]; vc_field_vals_tac) (hwr := hwr)
      (vWb := by simp only [d3Vals]; vc_field_vals_tac)
      (vWs := by simp only [d3Vals]; vc_field_vals_tac)
      (vWm := by simp only [d3Vals]; vc_field_vals_tac)
      (vWin := by simp only [d3Vals]; vc_field_vals_tac)
      (vPrev := by simp only [d3Vals]; vc_field_vals_tac)
      (vHead := by simp only [d3Vals]; vc_field_vals_tac)
      (vHb := by simp only [d3Vals]; vc_field_vals_tac)
      (vHs := by simp only [d3Vals]; vc_field_vals_tac)
      (vHm := by simp only [d3Vals]; vc_field_vals_tac)
      (vHsh := by simp only [d3Vals]; vc_field_vals_tac)
      (vHw := by simp only [d3Vals]; vc_field_vals_tac)
      (vLb := by simp only [d3Vals]; vc_field_vals_tac)
      (vPb := by simp only [d3Vals]; vc_field_vals_tac)
      (vPbs := by simp only [d3Vals]; vc_field_vals_tac)
      (vSb := by simp only [d3Vals]; vc_field_vals_tac)
      (vSe := by simp only [d3Vals]; vc_field_vals_tac)
      (vLv := by simp only [d3Vals]; vc_field_vals_tac) (hlv := ⟨c6, c7⟩)
      (vSg := by simp only [d3Vals]; vc_field_vals_tac) (hsg := ⟨c8, c9⟩)
      (vMe := by simp only [d3Vals]; vc_field_vals_tac)
      (hwbn := ⟨by omega, by omega⟩) (hhbn := ⟨by omega, by omega⟩) (hhsh := ⟨by omega, by omega⟩)
      (hlbe := ⟨by omega, by omega⟩)
      (hb := hsbq) (hsk := hmeta.2.2.2.1.trans d6) (hsp := hmeta.2.2.1.trans d7)
      (hsz := by rw [hmeta.1]; exact d8) (hsal := by rw [hmeta.2.1]; exact d9)
      (hba := by rw [hmeta.2.2.2.2]; exact d10) (hzb := hzb)
      (hwb := wq) (hwk := hw_k) (hwp := hw_p) (hwsz := by omega) (hwal := by omega)
      (hpb := pq) (hpk := hp_k) (hpp := hp_p) (hpsz := by omega) (hpal := by omega) (hpba := by omega)
      (hpu := hp_un)
      (hhb := hq) (hhk := hh_k) (hhp := hh_p) (hhsz := by rw [hh_sz, e7]; exact Nat.le_refl _) (hhal := by omega)
      (hhba := by omega)
      (hbb := bq) (hbk := hb_k) (hbp := hb_p) (hbsz := by omega) (hbal := by omega)
      (hnd := by
        have := w_st; have := p_st; have := h_st; have := b_st; have := p_w; have := h_w; have := b_w
        have := h_p; have := b_p; have := b_h
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun h => h⟩ <;> (intro e; subst e; contradiction))
  have hsb_own : sb ∉ (⟨stBid, wbk, pvk, hdk, pbk⟩ : DeflateWitness).ownedList := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => d4 e.symm, fun e => w_sb e.symm, fun e => p_sb e.symm, fun e => h_sb e.symm,
      fun e => b_sb e.symm⟩
  have hown_m : ∀ b ∈ (⟨stBid, wbk, pvk, hdk, pbk⟩ : DeflateWitness).ownedList, m.blocks b = none := by
    intro b hb
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact d1'
    · exact hwm
    · exact hpm
    · exact hhm
    · exact hbm
  have hfresh : HeapBlocksFreshFromLib m0 os0 (⟨stBid, wbk, pvk, hdk, pbk⟩ : DeflateWitness).ownedList :=
    fun b hb => Zlib.Proof.InflateCopy.m0_fresh_of_m_none_copy hlib (hown_m b hb)
  refine ⟨⟨hlibq, .ptr sb soff, sb, soff, ⟨stBid, wbk, pvk, hdk, pbk⟩, rfl, rfl, d5_tc sq5.s1, hai, hsb_own,
    hfresh⟩, ?_⟩
  -- stream fields `next_in` … preserved from `m2` to `q5`
  have sbs : ∀ {mm : Mem}, (∃ blk, mm.blocks sb = some blk) → (mm.blocks sb).isSome = true := by
    intro mm ⟨blk, hb⟩; simp [hb]
  have fpq : DI2FP prog.tags m2 q5 sb soff :=
    (DI2FP.of_sh2 sh3 hcomp (by decide)).trans <| (DI2FP.of_le hw_le (sbs (cell1 sh3).1)).trans <|
    (DI2FP.of_sh2 shw hcomp (by decide)).trans <| (DI2FP.of_le hp_le (sbs (cell1 shw).1)).trans <|
    (DI2FP.of_sh2 shp hcomp (by decide)).trans <| (DI2FP.of_le hh_le (sbs (cell1 shp).1)).trans <|
    (DI2FP.of_sh2 shx hcomp (by decide)).trans <| (DI2FP.of_le hb_le (sbs (cell1 shx).1)).trans <|
    (DI2FP.of_sh2 sq5 hcomp (by decide))
  have hq5wrap : readIntField? prog.tags q5 (.ptr stBid 0) "internal_state" "wrap" = some wr.toInt :=
    d7_rif (structAt_readField?_eq sq5.s2 rfl (by deflate_schema_field_tac) (by simp only [d3Vals]; vc_field_vals_tac))
  have hsoff0 : 0 ≤ soff.toInt := by
    rcases htc with ⟨_, _, _, hpt, _, _, hin0, _⟩; cases hpt; exact (inBounds_iff.mp hin0).1
  intro rv m' os' hpo
  obtain ⟨⟨hrv, hos', hlib', strmPtr, sb2, soff2, dw2, hargs2, hpt2, hai2, hsi, hacc, htin, htout, hgz, hwrap,
    hflds, hmsg, _, _, _, _, hslkR⟩, sb3, soff3, dw3, hargs3, hai3, hle3⟩ := hpo
  subst hos' hrv
  injection hargs2 with e2; subst e2
  injection hpt2 with e2 e2'; subst e2 e2'
  injection hargs3 with e3; injection e3 with e3 e3'; subst e3 e3'
  have edw2 := d7_dw_eq hai hai2; subst edw2
  have edw3 := d7_dw_eq hai hai3; subst edw3
  have hLT := d7_total LEm hle3
    (by
      intro b hb
      simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false]
      simp only [optPtr, Val.ptr.injEq, and_true, false_or] at hb
      rcases hb with rfl | (((rfl | rfl) | rfl) | rfl) <;> simp)
    hown_m d1'
  have hspp : ∀ b, (TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∨ False) →
      PtrBlock (.ptr sb soff) = some b := by
    rintro b (⟨r, hr, hrb⟩ | h)
    · rcases List.mem_singleton.mp hr with rfl; dsimp only at hrb; subst hrb; rfl
    · exact h.elim
  have hwrap' := hwrap _ hq5wrap
  have hnn : ¬ wr.toInt < 0 := by omega
  simp only [hnn, ↓reduceIte] at hwrap'
  rw [c10] at hwrap'
  refine ⟨⟨⟨rfl, hlib', .ptr sb soff, lv, me, wb, ml, st, ss, .ptr vb voff, 0, rfl, rfl,
      LocalEffect.to_stackPostPreserved hLT hspp,
      Or.inl ⟨by decide, sb, soff, _, rfl, hsb_own, fun b hb => by simp [hown_m b hb], hfresh, hsi, hacc, hgz,
        hwrap', fun fld hf => (hflds fld hf).trans ((hfq.trans fpq) fld (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> simp [di2FPFlds])), hmsg,
        LocalEffect.to_preservesOutsideRange hLT (fun h => h) (fun h => h) (fun i ⟨r, hr, h1, h2, h3⟩ => by
          rcases List.mem_singleton.mp hr with rfl
          dsimp only at h2 h3
          have := Int.toNat_of_nonneg hsoff0
          omega),
        LocalEffect.to_framePreserved hLT
          (fun b hs hna => ⟨fun ⟨r, hr, hrb⟩ => by
              rcases List.mem_singleton.mp hr with rfl; dsimp only at hrb; subst hrb; exact hna (Or.inl rfl),
            id, id⟩)
          (fun b _ hna hb => hna (Or.inr hb)),
        LocalEffect.to_noHeapLeak hLT (fun _ h => h)⟩⟩,
    .ptr sb soff, _, _, _, rfl, hLT, hspp, fun b hb => ⟨by simp [hown_m b hb], (hfresh b hb).1, (hfresh b hb).2,
      sb, soff, _, rfl, hsi, hb⟩⟩, ?_⟩
  intro strmPtr r hh hr
  simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
  cases hr
  exact Or.inl ⟨by decide, sb, soff, _, rfl, htin, htout, hsi, hLT, hslkR⟩

end Zlib.Proof
