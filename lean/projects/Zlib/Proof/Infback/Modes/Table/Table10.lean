import Zlib.Proof.Infback.Modes.Table.Table9

/-!
# `Zlib.Proof.InfbackModesTable10` — generic `inflate_table` postcondition handling
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- After `inflate_table(tc, ...)` writing `next` and `lenbits` (generic over arguments). -/
theorem ib_table_post_len {ctx : IbCtx} {strict : Bool} (hfp : InflateTableFootprint ctx)
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {rv' : Val} {m' : Mem} {os' : OSState}
    {tc lo c toff root0 : Nat}
    (hc : IbCore ctx strict rv sf sv s) (htc : tc ≤ 2)
    (hpre : InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 (BitVec.ofNat 32 tc), .ptr ctx.ibw.stBid (Int64.ofNat lo), .int .u32 (BitVec.ofNat 32 c),
       .ptr ctx.ibw.stBid (Int64.ofNat 160), .ptr ctx.ibw.stBid (Int64.ofNat 136),
       .ptr ctx.ibw.stBid (Int64.ofNat 808)])
    (hrdT : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.ibw.stBid (Int64.ofNat toff)))
    (hrdB : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 root0)))
    (hroot0 : root0 < 2 ^ 32) (htoff : 1384 ≤ toff) (htoff2 : toff ≤ 8312)
    (htoffc : toff + 4 * inflateTableMinCap tc ≤ 8312)
    (hpo : InfbackTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 (BitVec.ofNat 32 tc), .ptr ctx.ibw.stBid (Int64.ofNat lo), .int .u32 (BitVec.ofNat 32 c),
       .ptr ctx.ibw.stBid (Int64.ofNat 160), .ptr ctx.ibw.stBid (Int64.ofNat 136),
       .ptr ctx.ibw.stBid (Int64.ofNat 808)] rv' m' os') :
    ∃ (r : BitVec 32) (L : Nat) (v : Val), rv' = .int .i32 r ∧ os' = s.os ∧
      IbCore ctx strict rv { sf with snext := v, lenbits := L } sv { s with mem := m' } ∧
      LocalEffect s.mem m' s.os s.os (ibTableRanges ctx 136 toff) (fun _ => False) (fun _ => False)
        (fun _ => False) ∧
      (r = 0 → 1 ≤ L ∧ L ≤ 15 ∧ ∃ used, v = .ptr ctx.ibw.stBid (Int64.ofNat (toff + 4 * used)) ∧
        2 ^ L ≤ used ∧ (tc = 1 → used ≤ 1332) ∧ (tc = 2 → used ≤ 400) ∧
        PrefixCodeTable ctx.prog.tags m' (.ptr ctx.ibw.stBid (Int64.ofNat toff)) L used (decide (tc = 2))) := by
  obtain ⟨stblk, hstb, _, _, hsz, _, _⟩ := st_block_meta_of_ibw hc.ibw_inv
  have heff := hfp s.mem s.os _ _ _ 136 toff rv' m' os' hpre hpo hrdT htoff
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htoffc) (by decide)
  obtain ⟨hos, hlib', r, hrv, _, tc', cv', lp', tp', bp', wp', lb', tpb', bpb', tb', wb', loff', tpo',
    bpo', toff', woff', cap', root0', hargs', _, htp', hbp', hrdT', hrdB', _, _, _, _, _, hfail, hsucc⟩ :=
    hpo.1.1
  subst hos
  simp only [List.cons.injEq, and_true] at hargs'
  obtain ⟨htc', _, _, htp2, hbp2, _⟩ := hargs'
  injection htc' with _ htc''
  subst htc''
  rw [← htp2] at htp'; rw [← hbp2] at hbp'
  injection htp' with htpb htpo; injection hbp' with hbpb hbpo
  subst htpb htpo hbpb hbpo
  rw [hrdT] at hrdT'; injection hrdT' with htv; injection htv with htb htoff'; subst htb htoff'
  have htcn : (BitVec.ofNat 32 tc).toNat = tc := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdN_conv : ∀ v, Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr = some v →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 160 (.ptr codeCTy) = some v := fun v h => by
    rw [ib_readVal_ptr_ty _ _ _ _ _ huffCodeCTy]; exact h
  have hfar := ibTableRanges_far ctx (bo := 136) (toff := toff) (by decide) (by decide) htoff
  by_cases hr0 : r.toInt = 0
  · obtain ⟨newOff, root', used, h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, hctv⟩ := hsucc hr0
    have hL : root' < 2 ^ 32 := by omega
    have hsf' := IbStateAt.after_table_len hc.state_at heff hstb hsz htoff
      (hrdN_conv _ h1) (Or.inr ⟨_, _, rfl⟩) h2 hL
    have hc' := IbCore.step_table hc hlib' heff (ibTableRanges_st ctx 136 toff)
      (ibTableRanges_touch ctx 136 toff) hfar hsf' rfl
    refine ⟨r, root', _, hrv, rfl, hc', heff, fun _ => ⟨h4, h6, used, ?_, h7,
      fun h => h10 (by rw [htcn]; exact h), fun h => h11 (by rw [htcn]; exact h), ?_, ?_⟩⟩
    · have hu : used ≤ 1732 := hctv.2.2.2.1
      have hto : (Int64.ofNat toff).toInt = (toff : Int) := int64_ofNat_toInt (by omega)
      have hnew : newOff = Int64.ofNat (toff + 4 * used) := by
        rw [← int64_ofInt_toInt_self newOff, h3, hto,
          show (toff : Int) + 4 * (used : Int) = ((toff + 4 * used : Nat) : Int) by omega]
        exact ib_i64_ofInt_nat _ (by omega)
      rw [hnew]
    · rw [htcn] at hctv; exact hctv
    · have := hpo.2 r _ _ _ _ _ _ _ _ _ _ newOff _ used hrv hr0 rfl hrdT h1 h2 h3
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL] at this
  · obtain ⟨hT, hB⟩ := hfail hr0
    have hsf' := IbStateAt.after_table_len hc.state_at heff hstb hsz htoff
      (hrdN_conv _ (hT.trans hrdT)) (Or.inr ⟨_, _, rfl⟩) (hB.trans hrdB) hroot0
    have hc' := IbCore.step_table hc hlib' heff (ibTableRanges_st ctx 136 toff)
      (ibTableRanges_touch ctx 136 toff) hfar hsf' rfl
    exact ⟨r, root0, _, hrv, rfl, hc', heff, fun h0 => absurd (by rw [h0]; rfl) hr0⟩

/-- After `inflate_table(tc, ...)` writing `next` and `distbits` (generic over arguments). -/
theorem ib_table_post_dist {ctx : IbCtx} {strict : Bool} (hfp : InflateTableFootprint ctx)
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {rv' : Val} {m' : Mem} {os' : OSState}
    {tc lo c toff root0 : Nat}
    (hc : IbCore ctx strict rv sf sv s) (htc : tc ≤ 2)
    (hpre : InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 (BitVec.ofNat 32 tc), .ptr ctx.ibw.stBid (Int64.ofNat lo), .int .u32 (BitVec.ofNat 32 c),
       .ptr ctx.ibw.stBid (Int64.ofNat 160), .ptr ctx.ibw.stBid (Int64.ofNat 140),
       .ptr ctx.ibw.stBid (Int64.ofNat 808)])
    (hrdT : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.ibw.stBid (Int64.ofNat toff)))
    (hrdB : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat 140) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 root0)))
    (hroot0 : root0 < 2 ^ 32) (htoff : 1384 ≤ toff) (htoff2 : toff ≤ 8312)
    (htoffc : toff + 4 * inflateTableMinCap tc ≤ 8312)
    (hpo : InfbackTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 (BitVec.ofNat 32 tc), .ptr ctx.ibw.stBid (Int64.ofNat lo), .int .u32 (BitVec.ofNat 32 c),
       .ptr ctx.ibw.stBid (Int64.ofNat 160), .ptr ctx.ibw.stBid (Int64.ofNat 140),
       .ptr ctx.ibw.stBid (Int64.ofNat 808)] rv' m' os') :
    ∃ (r : BitVec 32) (L : Nat) (v : Val), rv' = .int .i32 r ∧ os' = s.os ∧
      IbCore ctx strict rv { sf with snext := v, distbits := L } sv { s with mem := m' } ∧
      LocalEffect s.mem m' s.os s.os (ibTableRanges ctx 140 toff) (fun _ => False) (fun _ => False)
        (fun _ => False) ∧
      (r = 0 → 1 ≤ L ∧ L ≤ 15 ∧ ∃ used, v = .ptr ctx.ibw.stBid (Int64.ofNat (toff + 4 * used)) ∧
        2 ^ L ≤ used ∧ (tc = 1 → used ≤ 1332) ∧ (tc = 2 → used ≤ 400) ∧
        PrefixCodeTable ctx.prog.tags m' (.ptr ctx.ibw.stBid (Int64.ofNat toff)) L used (decide (tc = 2))) := by
  obtain ⟨stblk, hstb, _, _, hsz, _, _⟩ := st_block_meta_of_ibw hc.ibw_inv
  have heff := hfp s.mem s.os _ _ _ 140 toff rv' m' os' hpre hpo hrdT htoff
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htoffc) (by decide)
  obtain ⟨hos, hlib', r, hrv, _, tc', cv', lp', tp', bp', wp', lb', tpb', bpb', tb', wb', loff', tpo',
    bpo', toff', woff', cap', root0', hargs', _, htp', hbp', hrdT', hrdB', _, _, _, _, _, hfail, hsucc⟩ :=
    hpo.1.1
  subst hos
  simp only [List.cons.injEq, and_true] at hargs'
  obtain ⟨htc', _, _, htp2, hbp2, _⟩ := hargs'
  injection htc' with _ htc''
  subst htc''
  rw [← htp2] at htp'; rw [← hbp2] at hbp'
  injection htp' with htpb htpo; injection hbp' with hbpb hbpo
  subst htpb htpo hbpb hbpo
  rw [hrdT] at hrdT'; injection hrdT' with htv; injection htv with htb htoff'; subst htb htoff'
  have htcn : (BitVec.ofNat 32 tc).toNat = tc := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdN_conv : ∀ v, Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr = some v →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 160 (.ptr codeCTy) = some v := fun v h => by
    rw [ib_readVal_ptr_ty _ _ _ _ _ huffCodeCTy]; exact h
  have hfar := ibTableRanges_far ctx (bo := 140) (toff := toff) (by decide) (by decide) htoff
  by_cases hr0 : r.toInt = 0
  · obtain ⟨newOff, root', used, h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, hctv⟩ := hsucc hr0
    have hL : root' < 2 ^ 32 := by omega
    have hsf' := IbStateAt.after_table_dist hc.state_at heff hstb hsz htoff
      (hrdN_conv _ h1) (Or.inr ⟨_, _, rfl⟩) h2 hL
    have hc' := IbCore.step_table hc hlib' heff (ibTableRanges_st ctx 140 toff)
      (ibTableRanges_touch ctx 140 toff) hfar hsf' rfl
    refine ⟨r, root', _, hrv, rfl, hc', heff, fun _ => ⟨h4, h6, used, ?_, h7,
      fun h => h10 (by rw [htcn]; exact h), fun h => h11 (by rw [htcn]; exact h), ?_, ?_⟩⟩
    · have hu : used ≤ 1732 := hctv.2.2.2.1
      have hto : (Int64.ofNat toff).toInt = (toff : Int) := int64_ofNat_toInt (by omega)
      have hnew : newOff = Int64.ofNat (toff + 4 * used) := by
        rw [← int64_ofInt_toInt_self newOff, h3, hto,
          show (toff : Int) + 4 * (used : Int) = ((toff + 4 * used : Nat) : Int) by omega]
        exact ib_i64_ofInt_nat _ (by omega)
      rw [hnew]
    · rw [htcn] at hctv; exact hctv
    · have := hpo.2 r _ _ _ _ _ _ _ _ _ _ newOff _ used hrv hr0 rfl hrdT h1 h2 h3
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL] at this
  · obtain ⟨hT, hB⟩ := hfail hr0
    have hsf' := IbStateAt.after_table_dist hc.state_at heff hstb hsz htoff
      (hrdN_conv _ (hT.trans hrdT)) (Or.inr ⟨_, _, rfl⟩) (hB.trans hrdB) hroot0
    have hc' := IbCore.step_table hc hlib' heff (ibTableRanges_st ctx 140 toff)
      (ibTableRanges_touch ctx 140 toff) hfar hsf' rfl
    exact ⟨r, root0, _, hrv, rfl, hc', heff, fun h0 => absurd (by rw [h0]; rfl) hr0⟩

end Zlib.Proof.Infback
