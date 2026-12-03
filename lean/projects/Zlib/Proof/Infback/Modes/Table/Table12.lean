import Zlib.Proof.Infback.Modes.Table.Table11

/-!
# `Zlib.Proof.InfbackModesTable12` — piece-4 statement lemmas (`lens[256]` check, `lens + nlen`)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem IbStateAt.set_distcode {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {v : Val}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 128 136)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 128) (.ptr codeConstTy) = some v)
    (hty : ValScalarTyped (.ptr codeConstTy) v) :
    IbStateAt ctx m' { sf with distcode := v } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, _, t3,
    r1, r2, r3, r4, r5, r6, r7, _, r9, r10, r11, r12, r13, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 128) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 136 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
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
    b12,
    t1,
    Or.inl hty,
    t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hlo 116 _ (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hlo 120 _ (by rw [sizeofTy_ptr]; decide)) r7,
    fun _ => hrd,
    IbRdK.congr (hhi 136 _ (by decide) (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hhi 140 _ (by decide) (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hhi 144 _ (by decide) (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hhi 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hhi 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hhi 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩

def ibLens256Check : AnnStmt :=
  .ifStmt (.binary .eq (.index (.arrow (.var "state") "lens") (.lit 256)) (.lit 0))
    (.block [.expr (ibMsg "invalid code -- missing end-of-block"), .expr (ibSetMode "BAD"), .breakStmt]) none

/-- `if (state->lens[256] == 0) { ...; state->mode = BAD; break; }` -/
theorem vc_lens256_check {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s) (hl : LensOk ctx s.mem (fun i => i = 256) 15)
    (hbad : ∀ s', IbCore ctx strict rv { sf with mode := MODE_BAD } sv s' → s'.os = s.os →
      k.onBreak s')
    (hok : k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibLens256Check := by
  obtain ⟨stblk, hstb, _, _, hsz, _, _⟩ := st_block_meta_of_ibw hc.ibw_inv
  obtain ⟨_, v, hv, _⟩ := hl 256 rfl
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibLens256Check
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_index_mk]
  refine ib_read_state_arr hc (ib_fl_arr ctx "lens" 168 640 (.int .u16) 320 2 (by zlib_schema_field_tac))
    (by simp) ?_
  rw [vcExprR_lit_mk]
  have hva : Sem.valAsInt? (Sem.ofIntCast .i32 256) = some (.i32, ((256 : Nat) : Int)) := rfl
  dsimp only [CTy.decay, CTy.unqual]
  rw [hva]
  try dsimp only
  have e168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  rw [e168, ib_evalPtrAdd_u16 hstb (by decide) (by change 168 + 2 * 256 ≤ _; omega)]
  try dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have e680 : Int64.ofInt ((Int64.ofNat 168).toInt + (256 : Nat) * 2) = Int64.ofNat (168 + 2 * 256) := rfl
  rw [e680, hv]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only
  rw [vcExprR_lit_mk]
  refine ib_vcBinary_int ⟨trivial, ?_⟩
  refine ib_vcBranch_int ?_ hok
  rw [vcStmtGen_block_cons_mk]
  refine vcStmtList_bad_msg (by decide) hc (fun s' hc' hos hr hs => ?_)
  try dsimp only
  rw [exitBlock_same_len (by rw [hr]) (by rw [hs])]
  exact hbad s' hc' hos

theorem ib_applyBinary_ptr_add_u16 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {blk : Block} {k : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hk : off.toInt.toNat + 2 * k ≤ blk.size)
    (hk32 : k < 2 ^ 32) :
    Sem.applyBinary cfg tags m .add (.ptr b off) (CTy.int .u16).ptr
      (.int .u32 (BitVec.ofNat IntKind.u32.bits k)) (.int .u32) =
      some (.ptr b (Int64.ofInt (off.toInt + k * 2)), (CTy.int .u16).ptr) := by
  have hadd := ib_evalPtrAdd_u16 (cfg := cfg) (tags := tags) hb h0 hk
  unfold Sem.applyBinary
  simp [CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.bits, IntKind.signed, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk32, hadd]

/-- `state->lens + state->nlen` -/
theorem ib_lens_plus_nlen_expr {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {mv : List String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s) (hmv : "state" ∉ mv) (hn : sf.nlen ≤ 320)
    (hK : K (.ptr ctx.ibw.stBid (Int64.ofNat (168 + 2 * sf.nlen))) (CTy.int .u16).ptr s mv []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv []
      (.binary .add (.arrow (.var "state") "lens") (.arrow (.var "state") "nlen")) K := by
  obtain ⟨stblk, hstb, _, _, hsz, _, _⟩ := st_block_meta_of_ibw hc.ibw_inv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    r12, _, _, _⟩ := hc.state_at
  have hb10 : sf.nlen < 2 ^ 32 := by omega
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_binary_mk]
  refine ib_read_state_arr hc (ib_fl_arr ctx "lens" 168 640 (.int .u16) 320 2 (by zlib_schema_field_tac))
    hmv ?_
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)) (r12 hb10) hmv rfl ?_
  dsimp only [CTy.decay]
  erw [vcBinary_ptr_add_int]
  have e168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  rw [e168]
  erw [ib_applyBinary_ptr_add_u16 hstb (by decide) (by change 168 + 2 * sf.nlen ≤ _; omega) hb10]
  try dsimp only
  have he : Int64.ofInt ((Int64.ofNat 168).toInt + (sf.nlen : Int) * 2) = Int64.ofNat (168 + 2 * sf.nlen) := by
    rw [show (Int64.ofNat 168).toInt = 168 from rfl,
      show (168 : Int) + (sf.nlen : Int) * 2 = ((168 + 2 * sf.nlen : Nat) : Int) by omega]
    exact ib_i64_ofInt_nat _ (by omega)
  rw [he]
  exact hK

end Zlib.Proof.Infback
