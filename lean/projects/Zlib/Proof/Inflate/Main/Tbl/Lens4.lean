import Zlib.Proof.Inflate.Main.Tbl.Lens3

/-!
# `Zlib.Proof.InflateMainTblLens4` — reading the LENS / DISTS posts; gaps `TlG40Lens` / `TlG40Dists`

`tl_lens_post` / `tl_dists_post`: from `FrozenInflateTablePost` of the LENS (resp. DISTS) call
(`root0 = LENBITS = 10`, resp. `DISTBITS = 8`), the new flat state (`IfCore` with the new `next` and
`lenbits` / `distbits` on success, unchanged on failure), the memory footprint
(`MemMutRange … [136, 8312)` + `ROExt`) and, on success, the table.  The root bound is the named
callee-gap clause `TlG40Lens` / `TlG40Dists` (stated as exactly what is used).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

/-- Gap G40 for `inflate_table(LENS, …)` with requested root `LENBITS = 10`: the returned root
`L` (stored at `&state->lenbits`) is at most 10. -/
def TlG40Lens (ctx : IfCtx) : Prop :=
  ∀ m os (nl : Nat) rv' m' os' (r : BitVec 32) (L : Nat),
    FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os (tlTblArgs ctx 1 168 nl 136) rv' m' os' →
    rv' = .int .i32 r → r.toInt = 0 →
    (∃ tb toff, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr tb toff)) →
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 10)) →
    Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 L)) → L ≤ 15 → L ≤ 10

/-- Gap G40 for `inflate_table(DISTS, …)` with requested root `DISTBITS = 8`. -/
def TlG40Dists (ctx : IfCtx) : Prop :=
  ∀ m os (lo nd : Nat) rv' m' os' (r : BitVec 32) (D : Nat),
    FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os (tlTblArgs ctx 2 lo nd 140) rv' m' os' →
    rv' = .int .i32 r → r.toInt = 0 →
    (∃ tb toff, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr tb toff)) →
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 140) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 8)) →
    Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 140) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 D)) → D ≤ 15 → D ≤ 8

theorem tl_ctv_of_reads {tags : TypeEnv} {m m' : Mem} {b : BlockId} {toff : Int64}
    {root count : Nat} {isDist : Bool}
    (hblk : ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk')
    (hrd : ∀ (o : Int64) (ty : CTy), toff.toInt ≤ o.toInt →
      o.toInt + sizeofTy tags ty ≤ toff.toInt + 4 * (count : Int) →
      Sem.readVal tags m' b o ty = Sem.readVal tags m b o ty)
    (h : CodeTableValid tags m (.ptr b toff) root count isDist) :
    CodeTableValid tags m' (.ptr b toff) root count isDist := by
  rcases h with ⟨h1, h2, h3, h4, b', off, blk, hp, hb, hin, hal, hslots⟩
  injection hp with hbb hoff
  subst hbb hoff
  obtain ⟨blk', hb', ⟨ms, ma, _, _, mba⟩⟩ := hblk blk hb
  have hsz := blk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  obtain ⟨hoff0, hoffsz⟩ := inBounds_iff.mp hin
  refine ⟨h1, h2, h3, h4, _, toff, blk', rfl, hb', ?_, ?_, fun i hi => ?_⟩
  · rw [inBounds_iff, ms]; exact ⟨hoff0, hoffsz⟩
  · simpa [Mem.isAligned, mba] using hal
  · rcases hslots i hi with ⟨op, bits, val, r0, r1, r2, b0, b1, b2, hv⟩
    have hl : ∀ k : Nat, k ≤ 2 →
        (Int64.ofInt (toff.toInt + 4 * (i : Int) + k)).toInt = toff.toInt + 4 * i + k :=
      fun k _ => int64_ofInt_toInt (by omega) (by omega)
    have hl0 : (Int64.ofInt (toff.toInt + 4 * (i : Int))).toInt = toff.toInt + 4 * i :=
      int64_ofInt_toInt (by omega) (by omega)
    have hl1 := hl 1 (by omega)
    have hl2 := hl 2 (by omega)
    push_cast at hl1 hl2
    refine ⟨op, bits, val, ?_, ?_, ?_, b0, b1, b2, hv⟩
    · rw [hrd _ _ (by rw [hl0]; omega) (by rw [hl0, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
      exact r0
    · rw [hrd _ _ (by rw [hl1]; omega) (by rw [hl1, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
      exact r1
    · rw [hrd _ _ (by rw [hl2]; omega) (by rw [hl2, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
      exact r2

theorem tl_lens_post {ctx : IfCtx} (hG : TlG40Lens ctx) {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {nl : Nat} {rv' : Val} {m' : Mem} {os' : OSState}
    (hc : IfCore ctx rv sf sv s) (hsn : sf.snext = .ptr ctx.iw.stBid (Int64.ofNat 1384))
    (hlb : sf.lenbits = 10)
    (hpo : FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      (tlTblArgs ctx 1 168 nl 136) rv' m' os') :
    ∃ r : BitVec 32, rv' = .int .i32 r ∧ os' = s.os ∧
      (∃ m3, MemMutRange s.mem m3 ctx.iw.stBid 136 8312 ∧ ROExt m3 m' ∧
        m'.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid) ∧
      (∀ (o n : Nat) (ty : CTy), sizeofTy ctx.prog.tags ty = n → 168 ≤ o → o + n ≤ 808 →
        Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat o) ty =
          Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat o) ty) ∧
      (r.toInt ≠ 0 → IfCore ctx rv sf sv ⟨s.regs, s.stack, m', os'⟩) ∧
      (r.toInt = 0 → ∃ L used : Nat, L ≤ 10 ∧ used ≤ 1332 ∧
        IfCore ctx rv { sf with snext := .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * used)), lenbits := BitVec.ofNat 32 L }
          sv ⟨s.regs, s.stack, m', os'⟩ ∧
        CodeTableValid ctx.prog.tags m' (.ptr ctx.iw.stBid (Int64.ofNat 1384)) L used false) := by
  obtain ⟨stblk, hstb, _, _, hsz, _, _⟩ := hc.base.st_meta
  have r15 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) =
      some sf.snext := hc.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])
  have r9 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 sf.lenbits) :=
    hc.state_at (136, 4, .int .u32, fun sf => .int .u32 sf.lenbits) (by simp [ifFieldTable])
  have hrdT : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.iw.stBid (Int64.ofNat 1384)) := by
    rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ codeCTy, r15, hsn]
  have hrdB : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 10)) := by rw [r9, hlb]; rfl
  have hpo' : FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 (BitVec.ofNat 32 1), .ptr ctx.iw.stBid (Int64.ofNat 168), .int .u32 (BitVec.ofNat 32 nl),
       .ptr ctx.iw.stBid (Int64.ofNat 160), .ptr ctx.iw.stBid (Int64.ofNat 136),
       .ptr ctx.iw.stBid (Int64.ofNat 808)] rv' m' os' := hpo
  have heff := FrozenInflateTablePost.localEffect_le (hi := 8312) hpo' hrdT (by decide)
  obtain ⟨hos, hlib', r, hrv, _, tc', cv', lp', tp', bp', wp', lb', tpb', bpb', tb', wb', loff', tpo',
    bpo', toff', woff', cap', root0', hargs', _, htp', hbp', hrdT', hrdB', _, _, _, _, _, hfail, hsucc⟩ := hpo.1
  subst hos
  unfold tlTblArgs at hargs'
  simp only [List.cons.injEq, and_true] at hargs'
  obtain ⟨htc2, _, _, htp2, hbp2, _⟩ := hargs'
  injection htc2 with _ htc3
  subst htc3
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
  have e160 : (Int64.ofNat 160).toInt.toNat = 160 := by decide
  have e136 : (Int64.ofNat 136).toInt.toNat = 136 := by decide
  have e1384 : (Int64.ofNat 1384).toInt.toNat = 1384 := by decide
  have e808 : (Int64.ofNat 808).toInt.toNat = 808 := by decide
  refine ⟨r, hrv, rfl, ⟨m3, hmmr, hro, hst3⟩, fun o n ty hn h1 h2 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · refine tl_rd_eff heff hstb hsz o n ty hn (by omega) (fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only; (try simp only [e160, e136, e1384, e808]); omega)
  · obtain ⟨hT, hB⟩ := hfail h0
    have hrN' : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) = some sf.snext := by
      rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ huffCodeCTy, hT, hrdT, hsn]
    have hsa := hsa_of 10 _ (hB.trans hrdB) hrN'
    have heq : { sf with snext := sf.snext, lenbits := BitVec.ofNat 32 10 } = sf := by
      rw [show (BitVec.ofNat 32 10 : BitVec 32) = sf.lenbits by rw [hlb]; rfl]
    rw [heq] at hsa
    exact IfCore.step_st_local hc heff' hlib' hsa
  · obtain ⟨newOff, root', used, hrN, hrL, hno, h1, _, h15, _, hu, _, hu1, _, hct⟩ := hsucc h0
    rw [hrdT] at hrdT'; injection hrdT' with h'; injection h' with htb htoff; subst htb htoff
    have hroot := hG _ _ _ _ _ _ r root' hpo hrv h0 ⟨_, _, hrdT⟩ hrdB hrL h15
    have hu' : used ≤ 1332 := hu1 (by decide)
    have hno' : newOff = Int64.ofNat (1384 + 4 * used) := by
      apply Int64.toInt_inj.mp
      rw [hno, int64_ofNat_toInt (by omega), int64_ofNat_toInt (by omega)]; push_cast; omega
    subst hno'
    have hrN' : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) =
        some (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * used))) := by
      rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ huffCodeCTy]; exact hrN
    refine ⟨root', used, hroot, hu', IfCore.step_st_local hc heff' hlib' (hsa_of root' _ hrL hrN'), ?_⟩
    exact hct

theorem tl_dists_post {ctx : IfCtx} (hG : TlG40Dists ctx) {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {lo nd u1 : Nat} (hu1 : u1 ≤ 1332) {rv' : Val} {m' : Mem} {os' : OSState}
    (hc : IfCore ctx rv sf sv s) (hsn : sf.snext = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * u1)))
    (hlb : sf.distbits = 8)
    (hpo : FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      (tlTblArgs ctx 2 lo nd 140) rv' m' os') :
    ∃ r : BitVec 32, rv' = .int .i32 r ∧ os' = s.os ∧
      (∃ m3, MemMutRange s.mem m3 ctx.iw.stBid 136 8312 ∧ ROExt m3 m' ∧
        m'.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid) ∧
      (∀ R cnt, cnt ≤ u1 →
        CodeTableValid ctx.prog.tags s.mem (.ptr ctx.iw.stBid (Int64.ofNat 1384)) R cnt false →
        CodeTableValid ctx.prog.tags m' (.ptr ctx.iw.stBid (Int64.ofNat 1384)) R cnt false) ∧
      (r.toInt ≠ 0 → IfCore ctx rv sf sv ⟨s.regs, s.stack, m', os'⟩) ∧
      (r.toInt = 0 → ∃ L used : Nat, L ≤ 8 ∧ used ≤ 400 ∧
        IfCore ctx rv { sf with snext := .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * (u1 + used))), distbits := BitVec.ofNat 32 L }
          sv ⟨s.regs, s.stack, m', os'⟩ ∧
        CodeTableValid ctx.prog.tags m' (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * u1))) L used true) := by
  have ht : (Int64.ofNat (1384 + 4 * u1)).toInt = ((1384 + 4 * u1 : Nat) : Int) := int64_ofNat_toInt (by omega)
  have htn : (Int64.ofNat (1384 + 4 * u1)).toInt.toNat = 1384 + 4 * u1 := by rw [ht]; rfl
  obtain ⟨stblk, hstb, _, _, hsz, _, _⟩ := hc.base.st_meta
  have r15 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) =
      some sf.snext := hc.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])
  have r9 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 140) (.int .u32) =
      some (.int .u32 sf.distbits) :=
    hc.state_at (140, 4, .int .u32, fun sf => .int .u32 sf.distbits) (by simp [ifFieldTable])
  have hrdT : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * u1))) := by
    rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ codeCTy, r15, hsn]
  have hrdB : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 140) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 8)) := by rw [r9, hlb]; rfl
  have hpo' : FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 (BitVec.ofNat 32 2), .ptr ctx.iw.stBid (Int64.ofNat lo), .int .u32 (BitVec.ofNat 32 nd),
       .ptr ctx.iw.stBid (Int64.ofNat 160), .ptr ctx.iw.stBid (Int64.ofNat 140),
       .ptr ctx.iw.stBid (Int64.ofNat 808)] rv' m' os' := hpo
  have heff := FrozenInflateTablePost.localEffect_le (hi := 8312) hpo' hrdT
    (by rw [htn]; show 1384 + 4 * u1 + 4 * 400 ≤ 8312; omega)
  rw [htn] at heff
  obtain ⟨hos, hlib', r, hrv, _, tc', cv', lp', tp', bp', wp', lb', tpb', bpb', tb', wb', loff', tpo',
    bpo', toff', woff', cap', root0', hargs', _, htp', hbp', hrdT', hrdB', _, _, _, _, _, hfail, hsucc⟩ := hpo.1
  subst hos
  unfold tlTblArgs at hargs'
  simp only [List.cons.injEq, and_true] at hargs'
  obtain ⟨htc2, _, _, htp2, hbp2, _⟩ := hargs'
  injection htc2 with _ htc3
  subst htc3
  rw [← htp2] at htp'; rw [← hbp2] at hbp'
  injection htp' with htpb htpo; injection hbp' with hbpb hbpo
  subst htpb htpo hbpb hbpo
  have hranges : ∀ r ∈ ([(ctx.iw.stBid, (Int64.ofNat 160).toInt.toNat, (Int64.ofNat 160).toInt.toNat + 8),
      (ctx.iw.stBid, (Int64.ofNat 140).toInt.toNat, (Int64.ofNat 140).toInt.toNat + 4),
      (ctx.iw.stBid, 1384 + 4 * u1, 8312),
      (ctx.iw.stBid, (Int64.ofNat 808).toInt.toNat, (Int64.ofNat 808).toInt.toNat + 2 * 288)] :
        List (BlockId × Nat × Nat)), r.1 = ctx.iw.stBid ∧ 136 ≤ r.2.1 ∧ r.2.2 ≤ 8312 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by dsimp only; first | decide | omega, by dsimp only; first | decide | omega⟩
  obtain ⟨⟨m3, hmmr, hro, hst3⟩, heff'⟩ := tl_split heff (fun r hr => (hranges r hr).1)
    (fun r hr => (hranges r hr).2) (by rw [hstb]; rfl)
  have hsa_of : ∀ (L : Nat) (nx : Val),
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 140) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 L)) →
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) = some nx →
      IfStateAt ctx m' { sf with snext := nx, distbits := BitVec.ofNat 32 L } := by
    intro L nx hrL hrN
    have hsa3 : IfStateAt ctx m3 { sf with snext := nx, distbits := BitVec.ofNat 32 L } :=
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
                    rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only; first | decide | omega))).trans
                  (hc.state_at _ (by simp [ifFieldTable])))
    exact hsa3.congr_st hst3
  have e160 : (Int64.ofNat 160).toInt.toNat = 160 := by decide
  have e140 : (Int64.ofNat 140).toInt.toNat = 140 := by decide
  have e808 : (Int64.ofNat 808).toInt.toNat = 808 := by decide
  refine ⟨r, hrv, rfl, ⟨m3, hmmr, hro, hst3⟩, fun R cnt hcnt hct => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · refine tl_ctv_of_reads (fun blk hb => ?_) (fun o ty ho1 ho2 => ?_) hct
    · obtain ⟨blk', hb', hm, _⟩ := hmmr.2.2 blk hb
      exact ⟨blk', hst3.trans hb', hm⟩
    · have h1384 : (Int64.ofNat 1384).toInt = 1384 := by decide
      rw [h1384] at ho1 ho2
      have hoe : o = Int64.ofNat o.toInt.toNat := by
        apply Int64.toInt_inj.mp; rw [int64_ofNat_toInt (by omega)]; omega
      rw [hoe]
      refine tl_rd_eff heff hstb hsz _ _ ty rfl (by omega) (fun r hr => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only; (try simp only [e160, e140, e808]); omega)
  · obtain ⟨hT, hB⟩ := hfail h0
    have hrN' : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) = some sf.snext := by
      rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ huffCodeCTy, hT, hrdT, hsn]
    have hsa := hsa_of 8 _ (hB.trans hrdB) hrN'
    have heq : { sf with snext := sf.snext, distbits := BitVec.ofNat 32 8 } = sf := by
      rw [show (BitVec.ofNat 32 8 : BitVec 32) = sf.distbits by rw [hlb]; rfl]
    rw [heq] at hsa
    exact IfCore.step_st_local hc heff' hlib' hsa
  · obtain ⟨newOff, root', used, hrN, hrL, hno, h1, _, h15, _, hu, _, _, hu2, hct⟩ := hsucc h0
    rw [hrdT] at hrdT'; injection hrdT' with h'; injection h' with htb htoff; subst htb htoff
    have hroot := hG _ _ _ _ _ _ _ r root' hpo hrv h0 ⟨_, _, hrdT⟩ hrdB hrL h15
    have hu' : used ≤ 400 := hu2 (by decide)
    have hno' : newOff = Int64.ofNat (1384 + 4 * (u1 + used)) := by
      apply Int64.toInt_inj.mp
      rw [hno, ht, int64_ofNat_toInt (by omega)]; push_cast; omega
    subst hno'
    have hrN' : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) =
        some (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * (u1 + used)))) := by
      rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ huffCodeCTy]; exact hrN
    refine ⟨root', used, hroot, hu', IfCore.step_st_local hc heff' hlib' (hsa_of root' _ hrL hrN'), ?_⟩
    exact hct

end Zlib.Proof.InflateMain.Tbl
