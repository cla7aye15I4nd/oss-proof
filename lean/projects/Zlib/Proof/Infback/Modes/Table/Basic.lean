import Zlib.Proof.Infback.Modes.Stored

/-!
# `Zlib.Proof.InfbackModesTable` — `TABLE` Case, Part 1 (header)

## Hand-off notes
(see end of file list; updated as slices complete)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-! ## 1. `IbStateAt` single-field updates -/

theorem IbStateAt.set_ncode {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {L : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 144 148)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 144) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with ncode := L } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, b8, _, b10, b11, b12, t1, t2, t3,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, _, r12, r13, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 144) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 148 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb (Or.inr hlo)
  exact ⟨b1,
    b2,
    b3,
    b4,
    b5,
    b6,
    b7,
    b8,
    Nat.le_of_lt hL,
    b10,
    b11,
    b12,
    t1,
    t2,
    t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hlo 116 _ (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hlo 120 _ (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hlo 128 _ (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hlo 136 _ (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hlo 140 _ (by rw [sizeofTy_int]; decide)) r10,
    fun _ => hrd,
    IbRdK.congr (hhi 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hhi 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hhi 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩

theorem IbStateAt.set_nlen {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {L : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 148 152)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 148) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with nlen := L } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, _, b11, b12, t1, t2, t3,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, _, r13, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 148) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 152 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb (Or.inr hlo)
  exact ⟨b1,
    b2,
    b3,
    b4,
    b5,
    b6,
    b7,
    b8,
    b9,
    Nat.le_of_lt hL,
    b11,
    b12,
    t1,
    t2,
    t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hlo 116 _ (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hlo 120 _ (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hlo 128 _ (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hlo 136 _ (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hlo 140 _ (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hlo 144 _ (by rw [sizeofTy_int]; decide)) r11,
    fun _ => hrd,
    IbRdK.congr (hhi 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hhi 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩

theorem IbStateAt.set_ndist {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {L : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 152 156)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 152) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with ndist := L } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, b12, t1, t2, t3,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, _, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 152) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 156 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb (Or.inr hlo)
  exact ⟨b1,
    b2,
    b3,
    b4,
    b5,
    b6,
    b7,
    b8,
    b9,
    b10,
    Nat.le_of_lt hL,
    b12,
    t1,
    t2,
    t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hlo 116 _ (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hlo 120 _ (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hlo 128 _ (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hlo 136 _ (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hlo 140 _ (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hlo 144 _ (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hlo 148 _ (by rw [sizeofTy_int]; decide)) r12,
    fun _ => hrd,
    IbRdK.congr (hhi 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩

theorem IbStateAt.set_shave {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {L : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 156 160)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 156) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with shave := L } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, _, t1, t2, t3,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, _, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 156) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 160 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb (Or.inr hlo)
  exact ⟨b1,
    b2,
    b3,
    b4,
    b5,
    b6,
    b7,
    b8,
    b9,
    b10,
    b11,
    Nat.le_of_lt hL,
    t1,
    t2,
    t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hlo 116 _ (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hlo 120 _ (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hlo 128 _ (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hlo 136 _ (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hlo 140 _ (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hlo 144 _ (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hlo 148 _ (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hlo 152 _ (by rw [sizeofTy_int]; decide)) r13,
    fun _ => hrd,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩

theorem IbStateAt.set_lenbits {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {L : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 136 140)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with lenbits := L } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, _, b8, b9, b10, b11, b12, t1, t2, t3,
    r1, r2, r3, r4, r5, r6, r7, r8, _, r10, r11, r12, r13, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 136) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 140 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb (Or.inr hlo)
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
    t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hlo 116 _ (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hlo 120 _ (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hlo 128 _ (by rw [sizeofTy_ptr]; decide)) r8,
    fun _ => hrd,
    IbRdK.congr (hhi 140 _ (by decide) (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hhi 144 _ (by decide) (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hhi 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hhi 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hhi 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩

theorem IbStateAt.set_distbits {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {L : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 140 144)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 140) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with distbits := L } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, _, b9, b10, b11, b12, t1, t2, t3,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, _, r11, r12, r13, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 140) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 144 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb (Or.inr hlo)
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
    t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hlo 116 _ (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hlo 120 _ (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hlo 128 _ (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hlo 136 _ (by rw [sizeofTy_int]; decide)) r9,
    fun _ => hrd,
    IbRdK.congr (hhi 144 _ (by decide) (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hhi 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hhi 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hhi 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩


/-! ## 2. Generic `u32` state-field write -/

theorem ib_write_state_u32 {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf sf' : IbFields} {sv : IbStkVals} {regs : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} (off L : Nat)
    (hc : IbCore ctx strict rv sf sv ⟨regs, stk, m, os⟩)
    (hlo : 96 ≤ off) (hhi : off + 4 ≤ 808) (hal : off % 4 = 0)
    (hsf : ∀ m', MemMutRange m m' ctx.ibw.stBid off (off + 4) →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat off) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 L)) → IbStateAt ctx m' sf')
    (hwh : sf'.whave = sf.whave) :
    ∃ m3, Sem.writeVal m ctx.ibw.stBid (Int64.ofNat off) (.int .u32)
        (.int .u32 (BitVec.ofNat 32 L)) = some m3 ∧
      IbCore ctx strict rv sf' sv ⟨regs, stk, m3, os⟩ ∧
      (∀ b, b ≠ ctx.ibw.stBid → m3.blocks b = m.blocks b) ∧
      MemMutRange m m3 ctx.ibw.stBid off (off + 4) := by
  obtain ⟨m3, hwr, hrd, hmut⟩ :=
    writeVal_state_scalar (m := m) hc.ibw_inv off (.int .u32)
      (.int .u32 (BitVec.ofNat 32 L)) (by rw [sizeofTy_int]; exact hhi)
      ⟨2, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; exact hal) rfl ⟨_, rfl⟩
  have hmut' : MemMutRange m m3 ctx.ibw.stBid off (off + 4) := by
    rw [sizeofTy_int] at hmut; exact hmut
  have hsf3 := hsf m3 hmut' hrd
  obtain ⟨_, _, hwin_ne_st⟩ := ctx.blocks_disj
  have hwin3 : IbWin ctx m3 sf'.whave rv.left rv.put := by
    rw [hwh]; exact hc.win_ok.congr_win (hmut'.2.1 _ hwin_ne_st)
  have hc3 := hc.step_st_mut hmut' (Or.inr (Or.inr (Or.inr ⟨hlo, by omega⟩))) hsf3 hwin3
  exact ⟨m3, hwr, hc3, fun b hb => hmut'.2.1 b hb, hmut'⟩

theorem ib_bv_add_small {x c : Nat} :
    BitVec.ofNat IntKind.u32.bits x +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (c : Int)).toInt =
      BitVec.ofNat IntKind.u32.bits (x + c) := by
  change BitVec.ofNat 32 x + BitVec.ofInt 32 (BitVec.ofInt 32 (c : Int)).toInt = _
  rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.ofNat_add_ofNat]; rfl

/-- `BITS(n) + c` (as in `state->nlen = BITS(5) + 257;`). -/
theorem ib_bits_plus_expr {ctx : IbCtx} {contracts : ContractEnv}
    {rv : IbRegs} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {n c : Nat} {sfx1 sfx2 sfx3 : LitSuffix} {lb1 lb2 lb3 : LitRadix} {raw1 raw2 raw3 : Option String}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hregs : s.regs = mkIbRegs ctx rv) (hh64 : rv.hold < 2 ^ 64) (hn : n < 31)
    (hmv : "hold" ∉ mv)
    (hK : K (.int .u32 (BitVec.ofNat 32 (rv.hold % 2 ^ n + c))) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.binary .add
        (.paren (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
          (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 sfx1 lb1 raw1) (.paren (.lit n .i32 sfx0 lb0 raw0))))
            (.lit 1 .i32 sfx2 lb2 raw2)))))
        (.lit c .i32 sfx3 lb3 raw3)) K := by
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_binary_mk]
  have hnbv : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (n : Int)) = (n : Int) := by
    change (BitVec.ofInt 32 (n : Int)).toInt = (n : Int)
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  refine vc_bits_expr (n := n) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits n)
    hregs hh64 (by omega) hnbv hmv (fun K' hK' => by rw [vcExprR_lit_mk]; exact hK') ?_
  rw [vcExprR_lit_mk]
  have hL : Sem.ofIntCast .i32 (c : Int) = .int .i32 (BitVec.ofInt IntKind.i32.bits (c : Int)) := rfl
  rw [hL]
  erw [vcBinary_add_u32_i32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [ib_bv_add_small (x := rv.hold % 2 ^ n) (c := c)]
  exact hK

/-- `state->fld = rhs;` for a `u32` field at offset `off`, given the value `L` of `rhs` and the
matching field update. -/
theorem vc_set_state_u32 {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf sf' : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {fld : String} {rhs : CExpr} {off L : Nat}
    (hc : IbCore ctx strict rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hoff : Int64.ofInt ((0 : Int64).toInt + (off : Nat)) = Int64.ofNat off)
    (hrhs : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv mh,
      "hold" ∉ mv → K (.int .u32 (BitVec.ofNat 32 L)) (.int .u32) s mv mh →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh rhs K)
    (hwr : ∃ m3, Sem.writeVal s.mem ctx.ibw.stBid (Int64.ofNat off) (.int .u32)
        (.int .u32 (BitVec.ofNat 32 L)) = some m3 ∧
      IbCore ctx strict rv sf' sv { s with mem := m3 })
    (hk : ∀ s', IbCore ctx strict rv sf' sv s' → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") fld) rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hrhs _ _ _ (by simp) ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  rw [hoff]
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  obtain ⟨m3, hwr3, hc3⟩ := hwr
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  rw [hwr3]
  exact hk _ hc3 rfl

/-! ## 3. Field reads and the symbol-count check -/

theorem vcBinary_gt_u32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .gt (.int .u32 bv1) (.int .u32) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .gt (bv1.toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .gt
    ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb]

/-- `state->fld` read for a `u32` field. -/
theorem ib_read_state_u32 {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off v : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int .u32) = some (.int .u32 (BitVec.ofNat 32 v)))
    (hmv : "state" ∉ mv) (hmh : mh = [])
    (hK : K (.int .u32 (BitVec.ofNat 32 v)) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.arrow (.var "state") fld) K := by
  subst hmh
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  dsimp only at hrd
  rw [hrd]
  exact ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), hK⟩

theorem ib_fl_u32 (ctx : IbCtx) (fld : String) (off : Nat)
    (h : inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl h

def ibTableCheck : AnnStmt :=
  .ifStmt (.logOr (.binary .gt (.arrow (.var "state") "nlen") (.lit 286))
      (.binary .gt (.arrow (.var "state") "ndist") (.lit 30)))
    (.block [.expr (ibMsg "too many length or distance symbols"), .expr (ibSetMode "BAD"), .breakStmt])
    none

/-- `if (state->nlen > 286 || state->ndist > 30) { ...; state->mode = BAD; break; }` -/
theorem vc_table_check {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hbad : ∀ s', IbCore ctx strict rv { sf with mode := MODE_BAD } sv s' → s'.os = s.os →
      k.onBreak s')
    (hok : sf.nlen ≤ 286 → sf.ndist ≤ 30 → k.normal s)
    (hb10 : sf.nlen < 2 ^ 32) (hb11 : sf.ndist < 2 ^ 32) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      ibTableCheck := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    r12, r13, _, _⟩ := hc.state_at
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibTableCheck
  have hfl1 := ib_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)
  have hfl2 := ib_fl_u32 ctx "ndist" 152 (by zlib_schema_field_tac)
  have h286 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 286).toInt).toNat = 286 := rfl
  have h30 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 30).toInt).toNat = 30 := rfl
  have e1 : (BitVec.ofNat IntKind.u32.bits sf.nlen).toNat = sf.nlen := by
    change (BitVec.ofNat 32 sf.nlen).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb10]
  have e2 : (BitVec.ofNat IntKind.u32.bits sf.ndist).toNat = sf.ndist := by
    change (BitVec.ofNat 32 sf.ndist).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb11]
  have hthen : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      ⟨mkIbRegs ctx rv, ctx.stkEnv, m, os⟩
      (.block [.expr (ibMsg "too many length or distance symbols"), .expr (ibSetMode "BAD"), .breakStmt]) := by
    rw [vcStmtGen_block_cons_mk]
    refine vcStmtList_bad_msg (by decide) hc (fun s' hc' hos hr hs => ?_)
    try dsimp only
    rw [exitBlock_same_len (by rw [hr]) (by rw [hs])]
    exact hbad s' hc' hos
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
  refine ib_read_state_u32 hc hfl1 (r12 hb10) (by simp) rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [vcBinary_gt_u32_i32]
  refine ⟨trivial, ?_⟩
  erw [h286, e1]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun _ => ⟨fun _ => hthen, fun h => absurd (show (1 : BitVec 32) ≠ 0 by decide) h⟩, fun h1 => ?_⟩
  have f1 : sf.nlen ≤ 286 := Classical.byContradiction fun hcon => by
    have hg : (sf.nlen : Int) > 286 := by omega
    apply h1; simp [Sem.cmpOrd, hg, IntKind.bits]
  rw [vcExprR_binary_mk]
  refine ib_read_state_u32 hc hfl2 (r13 hb11) (by simp) rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [vcBinary_gt_u32_i32]
  refine ⟨trivial, ?_⟩
  erw [h30, e2]
  try dsimp only
  refine ⟨fun _ => ⟨fun _ => hthen, fun h => absurd (show (1 : BitVec 32) ≠ 0 by decide) h⟩, fun h2 => ?_⟩
  have f2 : sf.ndist ≤ 30 := Classical.byContradiction fun hcon => by
    have hg : (sf.ndist : Int) > 30 := by omega
    apply h2; simp [Sem.cmpOrd, hg, IntKind.bits]
  exact ⟨fun h => absurd rfl h, fun _ => hok f1 f2⟩

/-! ## 4. The `TABLE` header at the `ModeW` level -/

def ibFieldBitsAnn (fld : String) (n c : Nat) : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") fld) (.binary .add (ibBitsE (.lit n)) (.lit c)))

/-- Annotated `TABLE` header (after `case TABLE:`), up to and including the symbol-count check. -/
def ibTableHead (ctx : IbCtx) (strict : Bool) : List AnnStmt :=
  [ ibNeedAnn ctx strict (fun _ => 14) (.lit 14),
    ibFieldBitsAnn "nlen" 5 257, ibDropAnn (.lit 5),
    ibFieldBitsAnn "ndist" 5 1, ibDropAnn (.lit 5),
    ibFieldBitsAnn "ncode" 4 4, ibDropAnn (.lit 4),
    ibTableCheck ]

theorem ibSwitchList_table_head (ctx : IbCtx) (strict : Bool) :
    (ibSwitchList.drop 17).take 9 =
      .caseStmt 16196 .nop :: AnnStmt.eraseList (ibTableHead ctx strict) := rfl

theorem ib_hold64 {ctx : IbCtx} {strict : Bool} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    {s : SymState} (hc : IbCore ctx strict rv sf sv s) : rv.hold < 2 ^ 64 := by
  have h1 := hc.hold_lt; have h2 := hc.bits_le
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))

/-- One `state->fld = BITS(n) + c;` step (`fld ∈ {nlen, ndist, ncode}`). -/
theorem vc_table_field {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf sf' : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {fld : String} {off n c : Nat}
    (hc : IbCore ctx strict rv sf sv s)
    (hn : n < 31)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hoff : Int64.ofInt ((0 : Int64).toInt + (off : Nat)) = Int64.ofNat off)
    (hlo : 96 ≤ off) (hhi : off + 4 ≤ 808) (hal : off % 4 = 0)
    (hsf : ∀ m', MemMutRange s.mem m' ctx.ibw.stBid off (off + 4) →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat off) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 (rv.hold % 2 ^ n + c))) → IbStateAt ctx m' sf')
    (hwh : sf'.whave = sf.whave)
    (hk : ∀ s', IbCore ctx strict rv sf' sv s' → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ibFieldBitsAnn fld n c) := by
  rcases s with ⟨regs, stk, m, os⟩
  obtain ⟨m3, hwr, hc3, _, _⟩ := ib_write_state_u32 off (rv.hold % 2 ^ n + c) hc hlo hhi hal hsf hwh
  exact vc_set_state_u32 hc hfl hoff
    (fun K mv mh hmv hK => ib_bits_plus_expr hc.regs_eq (ib_hold64 hc) hn hmv hK) ⟨m3, hwr, hc3⟩ hk

theorem ib_mod_add_lt (h n c : Nat) (hn : n ≤ 5) (hc : c ≤ 257) : h % 2 ^ n + c < 2 ^ 32 := by
  have h1 : h % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have h2 : 2 ^ n ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hn
  have h3 : (2 : Nat) ^ 5 = 32 := by decide
  omega

/-- The `TABLE` header: `NEEDBITS(14)`, the three count fields with `DROPBITS`, and the
"too many length or distance symbols" `BAD` arm, at the `ModeW` level. -/
theorem vc_table_head_W {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    {rest : List CStmt}
    (hrest : ∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_TABLE)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s')
    (hnext : ∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_TABLE →
      257 ≤ sf'.nlen → sf'.nlen ≤ 286 → 1 ≤ sf'.ndist → sf'.ndist ≤ 30 →
      4 ≤ sf'.ncode → sf'.ncode ≤ 19 → rv'.bits ≤ 7 →
      (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits + 14 < n) →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts rest k))) :
    W Q (.running (.stmt .nop) env blks m s.os
      (.stmts (AnnStmt.eraseList (ibTableHead ctx strict) ++ rest) k)) := by
  obtain ⟨rv, sf, sv, hc, hn, hact, _⟩ := hinv
  have hm0 : sf.mode = MODE_TABLE := by
    rw [hc.readNat_mode] at hmode; exact Option.some.inj hmode
  have hn_act : strict = true → n = 1 + infbackProgMeas s.os rv.have_ rv.bits := by
    intro hs
    have ha : isActiveMode sf.mode := by rw [hm0]; decide
    rw [hn hs, hc.ibMeas_eq]; simp only [ha, ↓reduceIte]
  have hnaB : ¬ isActiveMode MODE_BAD := by decide
  -- `NEEDBITS(14);`
  refine wpMode_cons_stmt hm ctx.inSpecs (ibNeedAnn ctx strict (fun _ => 14) (.lit 14)) _
    (fun s' => ∃ rv1 nx1, IbCore ctx strict rv1 sf { sv with next := nx1 } s' ∧ 14 ≤ rv1.bits ∧
      rv1.bits ≤ 21 ∧ (strict = true → infbackProgMeas s'.os rv1.have_ rv1.bits ≤ infbackProgMeas s.os rv.have_ rv.bits))
    (ib_nolbl_append hrest ((ibTableHead ctx strict).drop 1) (fun _ => rfl)) hk hr
    (vc_needbits (e := .lit 14) (nValFn := fun _ => 14) (ik := .i32)
      (nbv := BitVec.ofInt IntKind.i32.bits 14) hc (Nat.le_of_ble_eq_true rfl) rfl
      (fun rv1 sv1 s1 K _ _ _ _ hK => ib_lit_vc hK) hg
      (fun rv' nx' s' hc' hlo hhi _ _ hpm => ⟨rv', nx', hc', hlo, by
        have := hact (by rw [hm0]; decide); omega, hpm⟩)) ?_
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨rv1, nx1, hc1, hb1, hb1hi, hpm1⟩
  let sv1 : IbStkVals := { sv with next := nx1 }
  -- `state->nlen = BITS(5) + 257;`
  let sf2 : IbFields := { sf with nlen := rv1.hold % 2 ^ 5 + 257 }
  refine wpMode_cons_stmt hm ctx.inSpecs (ibFieldBitsAnn "nlen" 5 257) _
    (fun s' => IbCore ctx strict rv1 sf2 sv1 s' ∧ s'.os = s1.os)
    (ib_nolbl_append hrest ((ibTableHead ctx strict).drop 2) (fun _ => rfl)) hk hr1
    (vc_table_field (off := 148) hc1 (by decide)
      (ib_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)) rfl (by decide) (by decide) (by decide)
      (fun m' hmut hrd => IbStateAt.set_nlen hc1.ibw_inv hc1.state_at hmut hrd
        (ib_mod_add_lt _ _ _ (by decide) (by decide))) rfl
      (fun s' hc' hos => ⟨hc', hos⟩)) ?_
  rintro cur2 s2 env2 blks2 m2 hr2 ⟨hc2, hos2⟩
  -- `DROPBITS(5);`
  let rv3 : IbRegs := { rv1 with hold := rv1.hold / 2 ^ 5, bits := rv1.bits - 5 }
  refine wpMode_cons_stmt hm ctx.inSpecs (ibDropAnn (.lit 5)) _
    (fun s' => IbCore ctx strict rv3 sf2 sv1 s' ∧ s'.os = s1.os)
    (ib_nolbl_append hrest ((ibTableHead ctx strict).drop 3) (fun _ => rfl)) hk hr2
    (vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 5) hc2 (by omega)
      (by decide) (fun s0 K _ _ _ _ hK => ib_lit_vc hK)
      (fun s' hc' _ hos => ⟨hc', hos.trans hos2⟩)) ?_
  rintro cur3 s3 env3 blks3 m3 hr3 ⟨hc3, hos3⟩
  -- `state->ndist = BITS(5) + 1;`
  let sf4 : IbFields := { sf2 with ndist := rv3.hold % 2 ^ 5 + 1 }
  refine wpMode_cons_stmt hm ctx.inSpecs (ibFieldBitsAnn "ndist" 5 1) _
    (fun s' => IbCore ctx strict rv3 sf4 sv1 s' ∧ s'.os = s1.os)
    (ib_nolbl_append hrest ((ibTableHead ctx strict).drop 4) (fun _ => rfl)) hk hr3
    (vc_table_field (off := 152) hc3 (by decide)
      (ib_fl_u32 ctx "ndist" 152 (by zlib_schema_field_tac)) rfl (by decide) (by decide) (by decide)
      (fun m' hmut hrd => IbStateAt.set_ndist hc3.ibw_inv hc3.state_at hmut hrd
        (ib_mod_add_lt _ _ _ (by decide) (by decide))) rfl
      (fun s' hc' hos => ⟨hc', hos.trans hos3⟩)) ?_
  rintro cur4 s4 env4 blks4 m4 hr4 ⟨hc4, hos4⟩
  -- `DROPBITS(5);`
  let rv5 : IbRegs := { rv3 with hold := rv3.hold / 2 ^ 5, bits := rv3.bits - 5 }
  refine wpMode_cons_stmt hm ctx.inSpecs (ibDropAnn (.lit 5)) _
    (fun s' => IbCore ctx strict rv5 sf4 sv1 s' ∧ s'.os = s1.os)
    (ib_nolbl_append hrest ((ibTableHead ctx strict).drop 5) (fun _ => rfl)) hk hr4
    (vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 5) hc4
      (by dsimp only [rv3]; omega)
      (by decide) (fun s0 K _ _ _ _ hK => ib_lit_vc hK)
      (fun s' hc' _ hos => ⟨hc', hos.trans hos4⟩)) ?_
  rintro cur5 s5 env5 blks5 m5 hr5 ⟨hc5, hos5⟩
  -- `state->ncode = BITS(4) + 4;`
  let sf6 : IbFields := { sf4 with ncode := rv5.hold % 2 ^ 4 + 4 }
  refine wpMode_cons_stmt hm ctx.inSpecs (ibFieldBitsAnn "ncode" 4 4) _
    (fun s' => IbCore ctx strict rv5 sf6 sv1 s' ∧ s'.os = s1.os)
    (ib_nolbl_append hrest ((ibTableHead ctx strict).drop 6) (fun _ => rfl)) hk hr5
    (vc_table_field (off := 144) hc5 (by decide)
      (ib_fl_u32 ctx "ncode" 144 (by zlib_schema_field_tac)) rfl (by decide) (by decide) (by decide)
      (fun m' hmut hrd => IbStateAt.set_ncode hc5.ibw_inv hc5.state_at hmut hrd
        (ib_mod_add_lt _ _ _ (by decide) (by decide))) rfl
      (fun s' hc' hos => ⟨hc', hos.trans hos5⟩)) ?_
  rintro cur6 s6 env6 blks6 m6 hr6 ⟨hc6, hos6⟩
  -- `DROPBITS(4);`
  let rv7 : IbRegs := { rv5 with hold := rv5.hold / 2 ^ 4, bits := rv5.bits - 4 }
  refine wpMode_cons_stmt hm ctx.inSpecs (ibDropAnn (.lit 4)) _
    (fun s' => IbCore ctx strict rv7 sf6 sv1 s' ∧ s'.os = s1.os)
    (ib_nolbl_append hrest ((ibTableHead ctx strict).drop 7) (fun _ => rfl)) hk hr6
    (vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 4) hc6
      (by dsimp only [rv5, rv3]; omega)
      (by decide) (fun s0 K _ _ _ _ hK => ib_lit_vc hK)
      (fun s' hc' _ hos => ⟨hc', hos.trans hos6⟩)) ?_
  rintro cur7 s7 env7 blks7 m7 hr7 ⟨hc7, hos7⟩
  -- symbol-count check
  have hmeas7 : strict = true → infbackProgMeas s7.os rv7.have_ rv7.bits + 14 < n := by
    intro hs
    have h1 := hpm1 hs
    have e1 := ib_meas_bits s1.os rv1.have_ rv1.bits
    have e7 := ib_meas_bits s7.os rv7.have_ rv7.bits
    have hb7 : rv7.bits + 14 = rv1.bits := by dsimp only [rv7, rv5, rv3]; omega
    have hh7 : rv7.have_ = rv1.have_ := rfl
    rw [hn_act hs]
    rw [hos7, hh7] at e7
    rw [hos7, hh7]
    omega
  refine wpMode_cons_stmt hm ctx.inSpecs ibTableCheck rest
    (fun s' => s' = s7 ∧ sf6.nlen ≤ 286 ∧ sf6.ndist ≤ 30)
    hrest hk hr7
    (vc_table_check hc7 (fun s' hc' _ => hbrk s'
      (fun hs => by
        rw [hn_act hs, hc'.ibMeas_eq]; simp only [hnaB, ↓reduceIte]; omega)
      ⟨_, _, _, hc', fun _ => rfl, fun hact => absurd hact hnaB, fun h => by cases h⟩)
      (fun h1 h2 => ⟨rfl, h1, h2⟩)
      (ib_mod_add_lt _ _ _ (by decide) (by decide)) (ib_mod_add_lt _ _ _ (by decide) (by decide))) ?_
  rintro cur8 s8 env8 blks8 m8 hr8 ⟨hs8, hnl8, hnd8⟩
  subst hs8
  have hm16 : rv5.hold % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
  exact hnext rv7 sf6 sv1 s8 cur8 env8 blks8 m8 hr8 hc7 hm0
    (Nat.le_add_left _ _) hnl8 (Nat.le_add_left _ _) hnd8 (Nat.le_add_left _ _)
    (by show rv5.hold % 2 ^ 4 + 4 ≤ 19; omega) (by show rv1.bits - 5 - 5 - 4 ≤ 7; omega) hmeas7

end Zlib.Proof.Infback
