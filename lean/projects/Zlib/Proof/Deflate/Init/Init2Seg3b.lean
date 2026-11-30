import Zlib.Proof.Deflate.Init.Init2Seg3
import Zlib.Proof.Deflate.Init.Init2Z

/-!
# `deflateInit2_` segment 3b (`Zlib.Proof.DeflateInit2Seg3b`): first field initialisation of the state
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "set_simp_r" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "cast_r" : tactic => `(tactic|
  first
  | rfl
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum,
      dend_ofInt_bmod]))

local macro "lk_simp" : tactic => `(tactic|
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "set_simp" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rd_arrow " hs:term " , " hv:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus exact $hv))

local macro "wr_arrow " hs:term : tactic => `(tactic| (
  apply sh1_vcExprDiscard_assign_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide))

local macro "cast_tac" : tactic => `(tactic|
  first
  | rfl
  | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]))

local macro "typed_tac" : tactic => `(tactic|
  (simp only [ValScalarTyped, CTy.unqual]
   first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inl trivial | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro))

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

/-- Write one scalar field of the `internal_state` struct tracked by a `SymHeap2`. -/
theorem d3_eq2 {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {mInit : Mem} {osInit : OSState}
    {sb st : BlockId} {soff addr : Int64} {v1 v2 : FieldVals} {w1 w2 : List String} {fr : BlockId → Prop}
    {fld : String} {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mInit osInit s.mem s.os sb soff zStreamSchema v1 w1 st 0 internalStateSchema v2 w2 fr)
    (hf : internalStateSchema.field? fld = some fd) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt ((0 : Int64).toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ st ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt ∨
      (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m', SymHeap2 prog.tags mInit osInit m' s.os sb soff zStreamSchema v1 w1 st 0 internalStateSchema
        (v2.set fd.name cv) (fd.name :: w2) fr →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((st, Int64.ofInt ((0 : Int64).toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh st addr fty rval rty K :=
  SymHeap2.vc_assign_eq2_by_mem sh (StructSchema.field?_mem hf).1 htyeq haddr hnc hmh hcast ht hk

/-- Write one scalar field of the `z_stream` struct tracked by a `SymHeap2`. -/
theorem d3_eq1 {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {mInit : Mem} {osInit : OSState}
    {sb st : BlockId} {soff addr : Int64} {v1 v2 : FieldVals} {w1 w2 : List String} {fr : BlockId → Prop}
    {fld : String} {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mInit osInit s.mem s.os sb soff zStreamSchema v1 w1 st 0 internalStateSchema v2 w2 fr)
    (hf : zStreamSchema.field? fld = some fd) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (soff.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ sb ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (soff.toInt + fd.off)).toInt ∨
      (Int64.ofInt (soff.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m', SymHeap2 prog.tags mInit osInit m' s.os sb soff zStreamSchema
        (v1.set fd.name cv) (fd.name :: w1) st 0 internalStateSchema v2 w2 fr →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((sb, Int64.ofInt (soff.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh sb addr fty rval rty K :=
  SymHeap2.vc_assign_eq1_by_mem sh (StructSchema.field?_mem hf).1 htyeq haddr hnc hmh hcast ht hk

local macro "eq2z " sh:term " , " fld:term " , " hz:term : tactic => `(tactic| (
  apply d3_eq2Z $sh $hz (fld := $fld)
  focus deflate_schema_field_tac
  focus dz_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq1z " sh:term " , " fld:term " , " hz:term : tactic => `(tactic| (
  apply d3_eq1Z $sh $hz (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq2 " sh:term " , " fld:term : tactic => `(tactic| (
  apply d3_eq2 $sh (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq1 " sh:term " , " fld:term : tactic => `(tactic| (
  apply d3_eq1 $sh (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

theorem d3_vu32 (x : Int) (h0 : 0 ≤ x) (h1 : x < 4294967296) :
    valIntNum IntKind.u32 (BitVec.ofInt 32 x) = x := by
  simp only [valIntNum, show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
  show ((BitVec.ofInt 32 x).toNat : Int) = x
  rw [BitVec.toNat_ofInt]; simp <;> omega

theorem d3_vu32' (x : Int) (h0 : 0 ≤ x) (h1 : x < 4294967296) :
    valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits x) = x := d3_vu32 x h0 h1

theorem d3_vadd (a b : Int) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b < 4294967296) :
    valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits a + BitVec.ofInt IntKind.u32.bits b) = a + b := by
  simp only [valIntNum, show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
  show ((BitVec.ofInt 32 a + BitVec.ofInt 32 b).toNat : Int) = a + b
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt]; simp <;> omega

theorem d3_inRange : ∀ n, n ≤ 16 → IntKind.i32.inRange (1 * 2 ^ n) = true := by decide

/-- Clean `internal_state` values after segment 3b (`hsv` is the `hash_shift` value). -/
def d3Vals (sb : BlockId) (soff : Int64) (wr : BitVec IntKind.i32.bits) (wbn hbn hbe : Nat) (hsv : Val) :
    FieldVals :=
  (((((((((FieldVals.empty.set "strm" (Val.ptr sb soff)).set "status" (.int .i32 (BitVec.ofInt 32 42))).set
    "wrap" (.int .i32 wr)).set "w_bits" (.int .u32 (BitVec.ofNat 32 wbn))).set
    "w_size" (.int .u32 (BitVec.ofNat 32 (2 ^ wbn)))).set "w_mask" (.int .u32 (BitVec.ofNat 32 (2 ^ wbn - 1)))).set
    "hash_bits" (.int .u32 (BitVec.ofNat 32 hbn))).set "hash_size" (.int .u32 (BitVec.ofNat 32 (2 ^ hbe)))).set
    "hash_mask" (.int .u32 (BitVec.ofNat 32 (2 ^ hbe - 1)))).set "hash_shift" hsv

def d3W : List String :=
  ["hash_shift", "hash_mask", "hash_size", "hash_bits", "w_mask", "w_size", "w_bits", "wrap", "status", "strm"]

theorem d3_L1 : ∀ n : Nat, n ≤ 16 → ofIntCast IntKind.u32
    (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (1 * 2 ^ n))) = .int .u32 (BitVec.ofNat 32 (2 ^ n)) := by
  decide

theorem d3_L2 : ∀ n : Nat, n ≤ 16 → ofIntCast IntKind.u32
    (valIntNum IntKind.u32
      (BitVec.ofInt IntKind.u32.bits
          (valIntNum IntKind.u32
            (BitVec.ofInt IntKind.u32.bits
              (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (1 * 2 ^ n))))) -
        BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))) =
    .int .u32 (BitVec.ofNat 32 (2 ^ n - 1)) := by
  decide

theorem d3_L3 : ∀ n : Nat, n ≤ 16 → ofIntCast IntKind.u32 (valIntNum IntKind.u32 (BitVec.ofInt 32 (n : Int))) =
    .int .u32 (BitVec.ofNat 32 n) := by
  decide

theorem d3_L4 : ∀ n : Nat, n ≤ 9 → ofIntCast IntKind.u32
    (valIntNum IntKind.u32
      (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofInt 32 (n : Int))) +
        BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 7)))) =
    .int .u32 (BitVec.ofNat 32 (n + 7)) := by
  decide

theorem d3_L5 : ∀ n : Nat, n ≤ 9 → ofIntCast IntKind.u32
    (valIntNum IntKind.u32
      (BitVec.ofInt IntKind.u32.bits
        (((BitVec.ofInt IntKind.u32.bits ((BitVec.ofInt 32 (n : Int)).toNat : Int) +
                BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 7).toInt +
              BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 3).toInt -
            BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat : Int).tdiv
          ((BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 3).toInt).toNat : Int)))) =
    .int .u32 (BitVec.ofNat 32 ((n + 7 + 2) / 3)) := by
  decide

theorem d3_L3' (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 16) :
    ofIntCast IntKind.u32 (valIntNum IntKind.u32 (BitVec.ofInt 32 x)) = .int .u32 (BitVec.ofNat 32 x.toNat) := by
  have := d3_L3 x.toNat (by omega); rwa [Int.toNat_of_nonneg h0] at this

theorem d3_L4' (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 9) : ofIntCast IntKind.u32
    (valIntNum IntKind.u32
      (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofInt 32 x)) +
        BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 7)))) =
    .int .u32 (BitVec.ofNat 32 (x.toNat + 7)) := by
  have := d3_L4 x.toNat (by omega); rwa [Int.toNat_of_nonneg h0] at this

theorem d3_L5' (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 9) : ofIntCast IntKind.u32
    (valIntNum IntKind.u32
      (BitVec.ofInt IntKind.u32.bits
        (((BitVec.ofInt IntKind.u32.bits ((BitVec.ofInt 32 x).toNat : Int) +
                BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 7).toInt +
              BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 3).toInt -
            BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat : Int).tdiv
          ((BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 3).toInt).toNat : Int)))) =
    .int .u32 (BitVec.ofNat 32 ((x.toNat + 7 + 2) / 3)) := by
  have := d3_L5 x.toNat (by omega); rwa [Int.toNat_of_nonneg h0] at this

theorem d3_L0 : ofIntCast IntKind.i32 (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 42)) =
    .int .i32 (BitVec.ofInt 32 42) := by decide

theorem d3_Lw (wr : BitVec IntKind.i32.bits) : ofIntCast IntKind.i32 (valIntNum IntKind.i32 wr) = .int .i32 wr := by
  simp only [ofIntCast, valIntNum, show IntKind.i32.signed = true from rfl, ↓reduceIte, BitVec.ofInt_toInt]

theorem d3_seg3b {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (m2 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (me ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (op1 : Val) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (stBlk : Block)
    (hsa : StructAt prog.tags m2 sb soff zStreamSchema true (di2Vals2 (.fnPtr "zcfree") op1))
    (hne : stBid ≠ sb) (hb : m2.blocks stBid = some stBlk) (hk : stBlk.kind = .heap) (hp : stBlk.perm = .rw)
    (hsz : 5968 ≤ stBlk.size) (hal : 8 ≤ stBlk.align) (hba : stBlk.baseAddr.toNat % 8 = 0)
    (hzb : ∀ i < 5968, stBlk.bytes i = .byte 0) (K : ContPost)
    (hw9 : 9 ≤ wb'.toInt) (hw15 : wb'.toInt ≤ 15) (hm1 : 1 ≤ ml.toInt) (hm9 : ml.toInt ≤ 9)
    (hK : ∀ m13 hsv, DZ m13 stBid → hsv = .int .u32 (BitVec.ofNat 32 ((ml.toInt.toNat + 7 + 2) / 3)) →
      SymHeap2 prog.tags m2 os m13 os sb soff zStreamSchema
        ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) ["state"] stBid 0 internalStateSchema
        (d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv) d3W (fun _ => False) →
      K.normal { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := m13, os := os }) :
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32) K
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := m2, os := os }
      (((((di2Stmts.drop 5).drop 3).drop 4).drop 3).take 11) := by
  have hok_d := internalStateLayoutOK_of_init h
  have hst_sa : StructAt prog.tags m2 stBid 0 internalStateSchema true FieldVals.empty :=
    HeapRwBlock.to_structAt_of_aligned hok_d ⟨stBlk, hb, hk, hp, hsz, hal⟩ (fun blk hb' => by
      rw [hb] at hb'; cases hb'; rw [isAligned_iff, show (0 : Int64).toInt = 0 by decide]
      exact ⟨by omega, by decide, by dsimp only [internalStateSchema]; omega⟩)
  have sh0 := SymHeap2.init (os := os) hne.symm hsa hst_sa
  have z0 := DZ.of_memset hb hzb
  have hsoff0 : 0 ≤ soff.toInt := by
    rcases hsa.cell with ⟨_, _, _, hin, _⟩; exact (inBounds_iff.mp hin).1
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  simp only [di2Regs3]
  -- `strm->state = (struct internal_state FAR *)s;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh0.s1
  rw [vcExprR_cast_mk, vcExprR_var_mk]
  rl_simp
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_of_pure (rv := .ptr stBid 0) (by cast_tac) ?_
  eq1z sh0 , "state" , z0
  intro m3 sh1 z1
  dsimp only
  -- `s->strm = strm;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh1.s2
  rw [vcExprR_var_mk]
  rl_simp
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  eq2z sh1 , "strm" , z1
  intro m4 sh2 z2
  dsimp only
  -- `s->status = INIT_STATE;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh2.s2
  rw [vcExprR_lit_mk]
  eq2z sh2 , "status" , z2
  intro m5 sh3 z3
  dsimp only
  -- `s->wrap = wrap;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh3.s2
  rw [vcExprR_var_mk]
  rl_simp
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  eq2z sh3 , "wrap" , z3
  intro m6 sh4 z4
  dsimp only
  -- `s->w_bits = (uInt)windowBits;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh4.s2
  rw [vcExprR_cast_mk, vcExprR_var_mk]
  rl_simp
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofInt 32 wb'.toInt)) (by cast_tac) ?_
  eq2z sh4 , "w_bits" , z4
  intro m7 sh5 z5
  dsimp only
  -- `s->w_size = 1 << s->w_bits;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh5.s2
  rw [vcExprR_binary_mk, vcExprR_lit_mk]
  rd_arrow sh5.s2 , (by vc_field_vals_tac)
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  have hwv : valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits
      (valIntNum IntKind.u32 (BitVec.ofInt 32 wb'.toInt))) = wb'.toInt := by
    rw [d3_vu32 _ (by omega) (by omega), d3_vu32' _ (by omega) (by omega)]
  have h1v : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1) = 1 := by decide
  rw [hwv, h1v, show IntKind.i32.promote = IntKind.i32 from rfl]
  simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
  refine ⟨⟨by omega, by change wb'.toInt < ((32 : Nat) : Int); omega, by decide,
    d3_inRange _ (by omega)⟩, ?_⟩
  eq2z sh5 , "w_size" , z5
  intro m8 sh6 z6
  dsimp only
  -- `s->w_mask = s->w_size - 1;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh6.s2
  rw [vcExprR_binary_mk]
  rd_arrow sh6.s2 , (by vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith IntKind.i32 = IntKind.u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  eq2z sh6 , "w_mask" , z6
  intro m9 sh7 z7
  dsimp only
  -- `s->hash_bits = (uInt)memLevel + 7;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh7.s2
  rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk]
  rl_simp
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofInt 32 ml.toInt)) (by cast_tac) ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith IntKind.i32 = IntKind.u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  eq2z sh7 , "hash_bits" , z7
  intro m10 sh8 z8
  dsimp only
  -- `s->hash_size = 1 << s->hash_bits;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh8.s2
  rw [vcExprR_binary_mk, vcExprR_lit_mk]
  rd_arrow sh8.s2 , (by vc_field_vals_tac)
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  have h7v : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 7) = 7 := by decide
  have hhb : valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32
      (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofInt 32 ml.toInt)) +
        BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 7))))) =
      ml.toInt + 7 := by
    rw [d3_vu32 _ (by omega) (by omega), h7v, d3_vadd _ _ (by omega) (by omega) (by omega),
      d3_vu32' _ (by omega) (by omega)]
  rw [hhb, h1v, show IntKind.i32.promote = IntKind.i32 from rfl]
  simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
  refine ⟨⟨by omega, by change ml.toInt + 7 < ((32 : Nat) : Int); omega, by decide,
    d3_inRange _ (by omega)⟩, ?_⟩
  eq2z sh8 , "hash_size" , z8
  intro m11 sh9 z9
  dsimp only
  -- `s->hash_mask = s->hash_size - 1;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sh9.s2
  rw [vcExprR_binary_mk]
  rd_arrow sh9.s2 , (by vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith IntKind.i32 = IntKind.u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  eq2z sh9 , "hash_mask" , z9
  intro m12 sh10 z10
  dsimp only
  -- `s->hash_shift = ((s->hash_bits + MIN_MATCH - 1) / MIN_MATCH);`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  wr_arrow sh10.s2
  vc_steps
  rd_arrow sh10.s2 , (by vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith IntKind.i32 = IntKind.u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  vc_steps
  refine ⟨by decide, ?_⟩
  eq2z sh10 , "hash_shift" , z10
  intro m13 sh11 z11
  dsimp only at sh11 ⊢
  simp only [d3_Lw, d3_L3' wb'.toInt (by omega) (by omega), d3_L1 _ (by omega : wb'.toInt.toNat ≤ 16),
    d3_L2 _ (by omega : wb'.toInt.toNat ≤ 16), d3_L4' ml.toInt (by omega) (by omega),
    d3_L1 _ (by omega : (ml.toInt + 7).toNat ≤ 16),
    d3_L2 _ (by omega : (ml.toInt + 7).toNat ≤ 16)] at sh11
  exact hK m13 _ z11 (d3_L5' ml.toInt (by omega) (by omega)) sh11

/-- Named hypothesis (segments 4–6): the body after the first field initialisation. -/
def DI2Tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m m2 m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (vlen : Nat) (op1 hsv : Val) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (stBlk : Block),
    LibGlobalsOk prog gEnv m0 os0 m os →
    m.strlenAt vb voff = some vlen →
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") →
    (m0.blocks sb).isNone = true → sb ≠ os0.errnoBlk →
    (op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff) →
    LocalEffect m m2 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun b => b = stBid) (fun _ => False) →
    DI2FP prog.tags m m2 sb soff →
    (m.blocks stBid).isNone = true → (m0.blocks stBid).isNone = true → stBid ≠ os0.errnoBlk → stBid ≠ sb →
    m2.blocks stBid = some stBlk → stBlk.kind = .heap → stBlk.perm = .rw → 5968 ≤ stBlk.size →
    8 ≤ stBlk.align → stBlk.baseAddr.toNat % 8 = 0 → (∀ i < 5968, stBlk.bytes i = .byte 0) →
    1 ≤ ml.toInt → ml.toInt ≤ 9 → me.toInt = 8 → 9 ≤ wb'.toInt → wb'.toInt ≤ 15 →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    wr.toInt = (if wb.toInt < 0 then 0 else if wb.toInt > 15 then 2 else 1) →
    hsv = .int .u32 (BitVec.ofNat 32 ((ml.toInt.toNat + 7 + 2) / 3)) →
    SymHeap2 prog.tags m2 os m3 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) ["state"] stBid 0 internalStateSchema
      (d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv) d3W (fun _ => False) →
    DZ m3 stBid →
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32)
      (di2KB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
        .int .i32 ml, .int .i32 st, .ptr vb voff, .int .i32 ss])
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := m3, os := os }
      (((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11)

theorem di2Tail4_of_tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (ht5 : DI2Tail5 h userExt) :
    DI2Tail4 h userExt := by
  intro m m2 os sb soff lv me wb ml st ss vb voff vlen op1 lv' wb' wr stBid stBlk hlib hvstr htc hm0_sb hsb_ne
    hop1 hsa heff hfq d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  rw [(List.take_append_drop 11 ((((di2Stmts.drop 5).drop 3).drop 4).drop 3)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ m3 hsv,
      hsv = .int .u32 (BitVec.ofNat 32 ((ml.toInt.toNat + 7 + 2) / 3)) ∧
      SymHeap2 prog.tags m2 os m3 os sb soff zStreamSchema
        ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) ["state"] stBid 0 internalStateSchema
        (d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv) d3W (fun _ => False) ∧
      DZ m3 stBid ∧ s' = { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := m3, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · exact d3_seg3b h userExt m2 os sb soff me ml st ss vb voff op1 lv' wb' wr stBid stBlk hsa d4 d5 d6 d7 d8 d9 d10 d11
      _ c4 c5 c1 c2 (fun m3 hsv z e sh => ⟨m3, hsv, e, sh, z, rfl⟩)
  · rintro s' ⟨m3, hsv, e, sh, z, rfl⟩
    exact ht5 m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk hlib hvstr htc
      hm0_sb hsb_ne hop1 heff hfq d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 e sh z

end Zlib.Proof
