import Zlib.Proof.Infback.Modes.Table.Table5

/-!
# `Zlib.Proof.InfbackModesTable6` — `inflate_table(CODES, ...)` precondition and call
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_st_aligned {blk : Block} (o a : Nat) (hba : blk.baseAddr.toNat % 8 = 0)
    (ha : 0 < a) (hadvd : a ∣ 8) (hoff : o % a = 0) (ho : (o : Int) < 2 ^ 63) :
    Mem.isAligned blk (Int64.ofNat o) a = true := by
  unfold Mem.isAligned
  have h := int64_ofNat_toInt ho
  rw [h]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Int.toNat_natCast]
  refine ⟨⟨by omega, ha⟩, ?_⟩
  have h1 : a ∣ blk.baseAddr.toNat := Nat.dvd_trans hadvd (Nat.dvd_of_mod_eq_zero hba)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add h1 (Nat.dvd_of_mod_eq_zero hoff))

theorem ib_st_inBounds {blk : Block} (o n : Nat) (hsz : 8328 ≤ blk.size) (h : o + n ≤ 8328) :
    Mem.inBounds blk (Int64.ofNat o) n = true := by
  have h' := int64_ofNat_toInt (n := o) (by omega)
  rw [inBounds_iff, h']; refine ⟨by omega, ?_⟩; rw [Int.toNat_natCast]; omega

theorem ib_readVal_ptr_ty (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (t1 t2 : CTy) :
    Sem.readVal tags m b off (.ptr t1) = Sem.readVal tags m b off (.ptr t2) := by
  unfold Sem.readVal; rfl

/-- `InflateTablePre` for `inflate_table(CODES, state->lens, 19, &state->next, &state->lenbits,
state->work)`. -/
theorem ib_codes_pre {ctx : IbCtx} {strict : Bool} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    {s : SymState}
    (hc : IbCore ctx strict rv sf sv s)
    (hsn : sf.snext = .ptr ctx.ibw.stBid (Int64.ofNat 1384)) (hlb : sf.lenbits = 7)
    (hl : LensOk ctx s.mem (fun i => i < 19) 7) :
    InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 0, .ptr ctx.ibw.stBid (Int64.ofNat 168), .int .u32 19,
       .ptr ctx.ibw.stBid (Int64.ofNat 160), .ptr ctx.ibw.stBid (Int64.ofNat 136),
       .ptr ctx.ibw.stBid (Int64.ofNat 808)] := by
  obtain ⟨stblk, hstb, _, hperm, hsz, _, hba⟩ := st_block_meta_of_ibw hc.ibw_inv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r9, _, _, _, _, _,
    r15⟩ := hc.state_at
  have hrdT : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.ibw.stBid (Int64.ofNat 1384)) := by
    rw [ib_readVal_ptr_ty _ _ _ _ _ codeCTy, ← hsn]; exact r15 (by rw [hsn]; exact fun h => by cases h)
  have hrdB : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 7)) := by rw [← hlb]; exact r9 (by rw [hlb]; decide)
  have hal2 := fun o (h : o % 2 = 0) (hb : o < 8328) => ib_st_aligned (blk := stblk) o 2 hba (by decide)
    ⟨4, rfl⟩ h (by omega)
  refine ⟨hc.frame.libOk, 0, _, 19, _, _, _, ctx.ibw.stBid, ctx.ibw.stBid, ctx.ibw.stBid,
    ctx.ibw.stBid, ctx.ibw.stBid, Int64.ofNat 168, Int64.ofNat 160, Int64.ofNat 136,
    Int64.ofNat 1384, Int64.ofNat 808, stblk, stblk, 1732, 7, rfl, by decide,
    fun _ => ⟨by decide, by decide⟩, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => by decide, fun h => absurd h (by decide), fun h => absurd h (by decide),
    rfl, ib_lens_readable hstb hsz hl, ⟨stblk, hstb, hal2 168 rfl (by decide)⟩, ?_,
    rfl, ⟨_, _, stblk, rfl, hstb, hperm, ib_st_inBounds 160 _ hsz (by rw [sizeofTy_ptr]; decide),
      ib_st_aligned 160 _ hba (by unfold alignofTy alignofAux; decide)
        ⟨1, by unfold alignofTy alignofAux; rfl⟩ (by unfold alignofTy alignofAux; rfl) (by decide)⟩,
    hrdT, hstb, hperm, by decide, ib_st_inBounds 1384 _ hsz (by decide), hal2 1384 rfl (by decide),
    rfl, ⟨_, _, stblk, rfl, hstb, hperm, ib_st_inBounds 136 _ hsz (by rw [sizeofTy_int]; decide),
      ib_st_aligned 136 _ hba (by rw [alignofTy_int]; decide) ⟨2, by rw [alignofTy_int]; rfl⟩
        (by rw [alignofTy_int]; rfl) (by decide)⟩,
    hrdB, by decide, by decide, rfl,
    ⟨_, _, stblk, rfl, hstb, hperm, ib_st_inBounds 808 _ hsz (by decide)⟩, hstb,
    hal2 808 rfl (by decide), ?_⟩
  · intro i hi
    obtain ⟨_, v, hv, hvb⟩ := hl i hi
    refine ⟨v, ?_, by simpa using hvb⟩
    have he : Int64.ofInt ((Int64.ofNat 168).toInt + 2 * (i : Int)) = Int64.ofNat (168 + 2 * i) := by
      rw [show (Int64.ofNat 168).toInt = 168 from rfl,
        show (168 : Int) + 2 * (i : Int) = ((168 + 2 * i : Nat) : Int) by omega]
      exact ib_i64_ofInt_nat _ (by omega)
    rw [he]; exact hv
  · simp only [DisjointByteRanges]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
        | exact Or.inr (Or.inl (by decide))
        | exact Or.inr (Or.inr (by decide))

def ibCodesArgs (ctx : IbCtx) : List Val :=
  [.int .u32 0, .ptr ctx.ibw.stBid (Int64.ofNat 168), .int .u32 19,
   .ptr ctx.ibw.stBid (Int64.ofNat 160), .ptr ctx.ibw.stBid (Int64.ofNat 136),
   .ptr ctx.ibw.stBid (Int64.ofNat 808)]

/-- After `inflate_table(CODES, ...)`: `IbCore` with the new `next` / `lenbits`. -/
theorem ib_codes_post {ctx : IbCtx} {strict : Bool} (hfp : InflateTableFootprint ctx)
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {rv' : Val} {m' : Mem} {os' : OSState}
    (hc : IbCore ctx strict rv sf sv s)
    (hsn : sf.snext = .ptr ctx.ibw.stBid (Int64.ofNat 1384)) (hlb : sf.lenbits = 7)
    (hl : LensOk ctx s.mem (fun i => i < 19) 7)
    (hpo : InfbackTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ibCodesArgs ctx) rv' m' os') :
    ∃ (r : BitVec 32) (L : Nat) (v : Val), rv' = .int .i32 r ∧ os' = s.os ∧
      IbCore ctx strict rv { sf with snext := v, lenbits := L } sv { s with mem := m' } ∧
      (r = 0 → 1 ≤ L ∧ L ≤ 15 ∧
        ∃ used, PrefixCodeTable ctx.prog.tags m' (.ptr ctx.ibw.stBid (Int64.ofNat 1384)) L used false) := by
  obtain ⟨stblk, hstb, _, _, hsz, _, _⟩ := st_block_meta_of_ibw hc.ibw_inv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r9, _, _, _, _, _,
    r15⟩ := hc.state_at
  have hrdT : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.ibw.stBid (Int64.ofNat 1384)) := by
    rw [ib_readVal_ptr_ty _ _ _ _ _ codeCTy, ← hsn]; exact r15 (by rw [hsn]; exact fun h => by cases h)
  have hrdB : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 7)) := by rw [← hlb]; exact r9 (by rw [hlb]; decide)
  have hpre := ib_codes_pre hc hsn hlb hl
  have heff := hfp s.mem s.os 0 19 _ 136 1384 rv' m' os' hpre hpo hrdT (by decide) (by decide) (by decide)
  obtain ⟨hos, hlib', r, hrv, _, tc', cv', lp', tp', bp', wp', lb', tpb', bpb', tb', wb', loff', tpo',
    bpo', toff', woff', cap', root0', hargs', _, htp', hbp', hrdT', hrdB', _, _, _, _, _, hfail, hsucc⟩ :=
    hpo.1.1
  subst hos
  unfold ibCodesArgs at hargs'
  simp only [List.cons.injEq, and_true] at hargs'
  obtain ⟨htc, _, _, htp2, hbp2, _⟩ := hargs'
  injection htc with _ htc'
  subst htc'
  rw [← htp2] at htp'; rw [← hbp2] at hbp'
  injection htp' with htpb htpo; injection hbp' with hbpb hbpo
  subst htpb htpo hbpb hbpo
  rw [hrdT] at hrdT'; injection hrdT' with htv; injection htv with htb htoff; subst htb htoff
  rw [hrdB] at hrdB'
  have hrdN_conv : ∀ v, Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr = some v →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 160 (.ptr codeCTy) = some v := fun v h => by
    rw [ib_readVal_ptr_ty _ _ _ _ _ huffCodeCTy]; exact h
  by_cases hr0 : r.toInt = 0
  · obtain ⟨newOff, root', used, h1, h2, h3, h4, h5, h6, _, _, _, _, _, hctv⟩ := hsucc hr0
    have hL : root' < 2 ^ 32 := by omega
    have hsf' := IbStateAt.after_table_len hc.state_at heff hstb hsz (by decide)
      (hrdN_conv _ h1) (Or.inr ⟨_, _, rfl⟩) h2 hL
    have hc' := IbCore.step_table hc hlib' heff (ibTableRanges_st ctx 136 1384)
      (ibTableRanges_touch ctx 136 1384) (ibTableRanges_far ctx (by decide) (by decide) (by decide)) hsf' rfl
    refine ⟨r, root', _, hrv, rfl, hc', fun _ => ⟨h4, h6, used, hctv, ?_⟩⟩
    have := hpo.2 r _ _ _ _ _ _ _ _ _ _ newOff _ used hrv hr0 rfl hrdT h1 h2 h3
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL] at this
  · obtain ⟨hT, hB⟩ := hfail hr0
    have hsf' := IbStateAt.after_table_len hc.state_at heff hstb hsz (by decide)
      (hrdN_conv _ (hT.trans hrdT)) (Or.inr ⟨_, _, rfl⟩) (hB.trans hrdB) (by decide)
    have hc' := IbCore.step_table hc hlib' heff (ibTableRanges_st ctx 136 1384)
      (ibTableRanges_touch ctx 136 1384) (ibTableRanges_far ctx (by decide) (by decide) (by decide)) hsf' rfl
    refine ⟨r, 7, _, hrv, rfl, hc', fun h0 => absurd (by rw [h0]; rfl) hr0⟩

end Zlib.Proof.Infback
