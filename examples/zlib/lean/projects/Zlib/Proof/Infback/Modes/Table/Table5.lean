import Zlib.Proof.Infback.Modes.Table.Table4

/-!
# `Zlib.Proof.InfbackModesTable5` — `inflate_table` call footprint and `IbStateAt` after the call
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Byte footprint of `inflate_table(type, lens, n, &state->next, &state->{len,dist}bits,
state->work)` when `state->next` points at `state->codes[...]` offset `toff`. -/
def ibTableRanges (ctx : IbCtx) (bo toff : Nat) : List (BlockId × Nat × Nat) :=
  [(ctx.ibw.stBid, 160, 168), (ctx.ibw.stBid, bo, bo + 4), (ctx.ibw.stBid, 808, 1384),
   (ctx.ibw.stBid, toff, 8312)]

theorem ibTableRanges_touch (ctx : IbCtx) (bo toff : Nat) :
    TouchesBlock (ibTableRanges ctx bo toff) ctx.ibw.stBid :=
  ⟨_, List.mem_cons_self .., rfl⟩

theorem ibTableRanges_st (ctx : IbCtx) (bo toff : Nat) : StRanges ctx (ibTableRanges ctx bo toff) := by
  intro r hr
  simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

theorem ibTableRanges_far (ctx : IbCtx) {bo toff : Nat} (hbo : 136 ≤ bo) (hbo2 : bo + 4 ≤ 160)
    (h1 : 1384 ≤ toff) : ∀ r ∈ ibTableRanges ctx bo toff, 136 ≤ r.2.1 ∧ r.2.2 ≤ 8312 := by
  intro r hr
  simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- STRENGTHENING HYPOTHESIS (spec gap): `FrozenInflateTablePost`'s write footprint for the table
is `toff + 4 * cap` for an existentially chosen `cap` with only a lower bound, so the caller
cannot exclude writes past `state->codes` (e.g. to `state->sane` at 8312). This states the
footprint the real `inflate_table` has for `inflateBack`'s arguments. -/
def InflateTableFootprint (ctx : IbCtx) : Prop :=
  ∀ (m : Mem) (os : OSState) (tc cv : BitVec 32) (lp : Val) (bo toff : Nat) (rv : Val)
    (m' : Mem) (os' : OSState),
    InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os
      [.int .u32 tc, lp, .int .u32 cv, .ptr ctx.ibw.stBid (Int64.ofNat 160),
       .ptr ctx.ibw.stBid (Int64.ofNat bo), .ptr ctx.ibw.stBid (Int64.ofNat 808)] →
    InfbackTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os
      [.int .u32 tc, lp, .int .u32 cv, .ptr ctx.ibw.stBid (Int64.ofNat 160),
       .ptr ctx.ibw.stBid (Int64.ofNat bo), .ptr ctx.ibw.stBid (Int64.ofNat 808)] rv m' os' →
    Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.ibw.stBid (Int64.ofNat toff)) →
    1384 ≤ toff → toff + 4 * inflateTableMinCap tc.toNat ≤ 8312 → bo ≤ 1000 →
    LocalEffect m m' os os' (ibTableRanges ctx bo toff) (fun _ => False) (fun _ => False) (fun _ => False)

/-- `InflateTableFootprint` from the exact-capacity `inflate_table` post
(`FrozenInflateTablePost.localEffect_le` with `hi = 8312`, the start of `state->sane`). -/
theorem inflateTableFootprint_holds (ctx : IbCtx) : InflateTableFootprint ctx := by
  intro m os tc cv lp bo toff rv m' os' _ hpo hrdT _ hcap hbo
  have hto : (Int64.ofNat toff).toInt.toNat = toff := by
    rw [int64_ofNat_toInt (by omega), Int.toNat_natCast]
  have hbo' : (Int64.ofNat bo).toInt.toNat = bo := by
    rw [int64_ofNat_toInt (by omega), Int.toNat_natCast]
  have h160 : (Int64.ofNat 160).toInt.toNat = 160 := by
    rw [int64_ofNat_toInt (by omega), Int.toNat_natCast]
  have h808 : (Int64.ofNat 808).toInt.toNat = 808 := by
    rw [int64_ofNat_toInt (by omega), Int.toNat_natCast]
  have h := FrozenInflateTablePost.localEffect_le (hi := 8312) hpo.1 hrdT (by rw [hto]; exact hcap)
  rw [hto, hbo', h160, h808] at h
  refine LocalEffect.mono ?_ ?_ (fun _ h => h) (fun _ h => h) h
  · rintro b i ⟨r, hr, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hb h1 h2
    · exact ⟨_, List.mem_cons_self .., hb, h1, h2⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hb, h1, h2⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))), hb, h1, h2⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hb, h1,
        by dsimp only; omega⟩
  · rintro b ⟨r, hr, hb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hb <;>
      exact ⟨_, List.mem_cons_self .., hb⟩

/-- `IbStateAt` after an `inflate_table` call writing `next` and `lenbits`. -/
theorem IbStateAt.after_table_len {ctx : IbCtx} {m m' : Mem} {os : OSState} {sf : IbFields}
    {toff L : Nat} {v : Val} {stblk : Block}
    (hsf : IbStateAt ctx m sf)
    (heff : LocalEffect m m' os os (ibTableRanges ctx 136 toff) (fun _ => False) (fun _ => False) (fun _ => False))
    (hstb : m.blocks ctx.ibw.stBid = some stblk) (hsz : 8328 ≤ stblk.size) (htoff : 1384 ≤ toff)
    (hrdN : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 160 (.ptr codeCTy) = some v)
    (hnty : ValScalarTyped (.ptr codeCTy) v)
    (hrdB : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 136 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with snext := v, lenbits := L } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, _, b8, b9, b10, b11, b12, t1, t2, _,
    r1, r2, r3, r4, r5, r6, r7, r8, _, r10, r11, r12, r13, r14, _⟩
  have hp := fun o ty hb hdis => ib_st_readVal_pres (ctx := ctx) heff (ibTableRanges_touch ctx 136 toff) hstb hsz o ty hb hdis
  exact ⟨b1,
    b2,
    b3,
    b4,
    b5,
    b6,
    Nat.le_of_lt hL,
    b8,
    b9,
    b10,
    b11,
    b12,
    t1,
    t2,
    Or.inl hnty,
    (hp 8 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)).trans r1,
    (hp 12 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)).trans r2,
    (hp 76 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)).trans r3,
    IbRdK.congr (hp 108 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r4,
    IbRdK.congr (hp 112 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r5,
    IbRdK.congr (hp 116 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r6,
    IbRdK.congr (hp 120 _ (by rw [sizeofTy_ptr]; decide) (by simp only [sizeofTy_ptr]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r7,
    IbRdK.congr (hp 128 _ (by rw [sizeofTy_ptr]; decide) (by simp only [sizeofTy_ptr]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r8,
    fun _ => hrdB,
    IbRdK.congr (hp 140 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r10,
    IbRdK.congr (hp 144 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r11,
    IbRdK.congr (hp 148 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r12,
    IbRdK.congr (hp 152 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r13,
    IbRdK.congr (hp 156 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r14,
    fun _ => hrdN⟩

/-- `IbStateAt` after an `inflate_table` call writing `next` and `distbits`. -/
theorem IbStateAt.after_table_dist {ctx : IbCtx} {m m' : Mem} {os : OSState} {sf : IbFields}
    {toff L : Nat} {v : Val} {stblk : Block}
    (hsf : IbStateAt ctx m sf)
    (heff : LocalEffect m m' os os (ibTableRanges ctx 140 toff) (fun _ => False) (fun _ => False) (fun _ => False))
    (hstb : m.blocks ctx.ibw.stBid = some stblk) (hsz : 8328 ≤ stblk.size) (htoff : 1384 ≤ toff)
    (hrdN : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 160 (.ptr codeCTy) = some v)
    (hnty : ValScalarTyped (.ptr codeCTy) v)
    (hrdB : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 140 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with snext := v, distbits := L } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, _, b9, b10, b11, b12, t1, t2, _,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, _, r11, r12, r13, r14, _⟩
  have hp := fun o ty hb hdis => ib_st_readVal_pres (ctx := ctx) heff (ibTableRanges_touch ctx 140 toff) hstb hsz o ty hb hdis
  exact ⟨b1,
    b2,
    b3,
    b4,
    b5,
    b6,
    b7,
    Nat.le_of_lt hL,
    b9,
    b10,
    b11,
    b12,
    t1,
    t2,
    Or.inl hnty,
    (hp 8 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)).trans r1,
    (hp 12 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)).trans r2,
    (hp 76 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)).trans r3,
    IbRdK.congr (hp 108 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r4,
    IbRdK.congr (hp 112 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r5,
    IbRdK.congr (hp 116 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r6,
    IbRdK.congr (hp 120 _ (by rw [sizeofTy_ptr]; decide) (by simp only [sizeofTy_ptr]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r7,
    IbRdK.congr (hp 128 _ (by rw [sizeofTy_ptr]; decide) (by simp only [sizeofTy_ptr]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r8,
    IbRdK.congr (hp 136 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r9,
    fun _ => hrdB,
    IbRdK.congr (hp 144 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r11,
    IbRdK.congr (hp 148 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r12,
    IbRdK.congr (hp 152 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r13,
    IbRdK.congr (hp 156 _ (by rw [sizeofTy_int]; decide) (by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits]; intro r hr _; simp only [ibTableRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)) r14,
    fun _ => hrdN⟩

end Zlib.Proof.Infback
