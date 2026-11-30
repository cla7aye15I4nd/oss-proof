import Zlib.Proof.Inflate.Main.Tbl.Post

/-!
# `Zlib.Proof.InflateMainTblFacts` — `TlCodesCallFacts` from gap G40; LENLENS closed modulo G40

`tl_codes_facts : TlG40 ctx → TlCodesCallFacts ctx`, and `tla_lenlens_G40`: the LENLENS arm with
only `TlG40`, the contract entry and the CODELENS continuation as hypotheses.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

theorem tl_codes_facts {ctx : IfCtx} (hG : TlG40 ctx) : TlCodesCallFacts ctx := by
  intro rv sf sv s hc hsn hlb hl
  refine ⟨tl_codes_pre hc hsn hlb hl, fun rv' m' os' hpo => ?_⟩
  obtain ⟨stblk, hstb, _, _, hsz, _, _⟩ := hc.base.st_meta
  have r15 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) =
      some sf.snext := hc.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])
  have r9 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 sf.lenbits) :=
    hc.state_at (136, 4, .int .u32, fun sf => .int .u32 sf.lenbits) (by simp [ifFieldTable])
  have hrdT : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.iw.stBid (Int64.ofNat 1384)) := by
    rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ codeCTy, r15, hsn]; rfl
  have hrdB : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 7)) := by rw [r9, hlb]; rfl
  have hpo' : FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 0, .ptr ctx.iw.stBid (Int64.ofNat 168), .int .u32 19,
       .ptr ctx.iw.stBid (Int64.ofNat 160), .ptr ctx.iw.stBid (Int64.ofNat 136),
       .ptr ctx.iw.stBid (Int64.ofNat 808)] rv' m' os' := hpo
  have heff := FrozenInflateTablePost.localEffect_le (hi := 8312) hpo' hrdT (by decide)
  obtain ⟨hos, hlib', r, hrv, _, tc', cv', lp', tp', bp', wp', lb', tpb', bpb', tb', wb', loff', tpo',
    bpo', toff', woff', cap', root0', hargs', _, htp', hbp', _, _, _, _, _, _, _, hfail, _⟩ := hpo.1
  subst hos
  unfold tlCodesArgs at hargs'
  simp only [List.cons.injEq, and_true] at hargs'
  obtain ⟨_, _, _, htp2, hbp2, _⟩ := hargs'
  rw [← htp2] at htp'; rw [← hbp2] at hbp'
  injection htp' with htpb htpo; injection hbp' with hbpb hbpo
  subst htpb htpo hbpb hbpo
  have hranges : ∀ r ∈ ([(ctx.iw.stBid, (Int64.ofNat 160).toInt.toNat, (Int64.ofNat 160).toInt.toNat + 8),
      (ctx.iw.stBid, (Int64.ofNat 136).toInt.toNat, (Int64.ofNat 136).toInt.toNat + 4),
      (ctx.iw.stBid, (Int64.ofNat 1384).toInt.toNat, 8312),
      (ctx.iw.stBid, (Int64.ofNat 808).toInt.toNat, (Int64.ofNat 808).toInt.toNat + 2 * 288)] :
        List (BlockId × Nat × Nat)), r.1 = ctx.iw.stBid ∧ 136 ≤ r.2.1 ∧ r.2.2 ≤ 8312 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by dsimp only; decide, by dsimp only; decide⟩
  obtain ⟨⟨m3, hmmr, hro, hst3⟩, heff'⟩ := tl_split heff (fun r hr => (hranges r hr).1)
    (fun r hr => (hranges r hr).2) (by rw [hstb]; rfl)
  -- the new flat state from the two new values
  have hsa_of : ∀ (L : Nat) (nx : Val),
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 L)) →
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) = some nx →
      IfStateAt ctx m' { sf with snext := nx, lenbits := BitVec.ofNat 32 L } := by
    intro L nx hrL hrN
    have hsa3 : IfStateAt ctx m3 { sf with snext := nx, lenbits := BitVec.ofNat 32 L } :=
      hc.state_at.of_mut hc.base.st_meta hmmr
        (fun e he hd => by
          simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hd (by decide))
        (fun e he hnd => by
          rw [readVal_eq_of_blocks_eq ctx.prog.tags hst3.symm]
          simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
              | exact absurd (by decide) hnd
              | exact hrL
              | exact hrN
              | exact (tl_rd_eff heff hstb hsz _ 4 (.int .u32) (sizeofTy_int _ _) (by decide)
                  (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only; decide))).trans
                  (hc.state_at _ (by simp [ifFieldTable])))
    exact hsa3.congr_st hst3
  by_cases h0 : r.toInt = 0
  · obtain ⟨L, used, hL, hu, hrL, hrN, hct⟩ := hG _ _ _ _ _ r hpo hrv h0 hrdT hrdB hl
    have hrN' : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) =
        some (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * used))) := by
      rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ huffCodeCTy]; exact hrN
    refine ⟨r, L, _, hrv, rfl, IfCore.step_st_local hc heff' hlib' (hsa_of L _ hrL hrN'),
      ⟨m3, hmmr, hro, hst3⟩, hL, ⟨used, by omega, rfl⟩, fun _ => ⟨used, hct, hu⟩⟩
  · obtain ⟨hT, hB⟩ := hfail h0
    have hrN' : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) =
        some (.ptr ctx.iw.stBid (Int64.ofNat 1384)) := by
      rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ huffCodeCTy]; exact hT.trans hrdT
    refine ⟨r, 7, _, hrv, rfl, IfCore.step_st_local hc heff' hlib' (hsa_of 7 _ (hB.trans hrdB) hrN'),
      ⟨m3, hmmr, hro, hst3⟩, by decide, ⟨0, by decide, rfl⟩, fun h => ?_⟩
    subst h; exact absurd rfl h0

/-- The LENLENS arm, modulo gap G40 and the CODELENS continuation. -/
theorem tla_lenlens_G40 {ctx : IfCtx} {strict : Bool} {rest : List AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hG : TlG40 ctx)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 113)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hcl : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      TlCodelensStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 :=
  tla_lenlens hr hno (tl_codesPre_of (ctx.hasContract_table strict hbud) (tl_codes_facts hG)) hcl

/-- LENLENS as TABLE's fall-through (the `hlen` argument of `ifa_table`), modulo G40 and CODELENS. -/
theorem tl_lenlens_step_G40 {ctx : IfCtx} {strict : Bool} {n : Nat} {kp : ContPost}
    {rest : List AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hG : TlG40 ctx)
    (hK : IfStepK ctx strict n kp)
    (hcl : TlCodelensStep ctx strict (ctx.contracts strict) n kp rest)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false) :
    IfLenlensStep ctx strict (ctx.contracts strict) n kp (tlLenlensAnn ctx strict rest) :=
  tl_lenlens_step hK (tl_codesPre_of (ctx.hasContract_table strict hbud) (tl_codes_facts hG)) hcl hno

end Zlib.Proof.InflateMain.Tbl
