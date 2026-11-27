import Zlib.Adler32
import Zlib.Proof.SymHeapBridge

/-!
# Method 2 Benchmark Slice 1 — `adler32_z` & `adler32` (`Zlib.Proof.BenchMethod2.Adler32`)

Re-proves `adler32_z` and `adler32` **100% from scratch** (without calling any theorem from
`Zlib/Proof/Adler32.lean`) using Method 2:
- Register-promoted `SymState` (`stack = []`, `mem = m` invariant throughout `adler32_z`)
- Deterministic `ROByteBuf` byte-read/advance lemmas (`vcExprR_index_var_u8`,
  `vcExprR_deref_postInc_var_u8`, `vcExprDiscard_addEq_var_u8`)
- Structural `DO16` reflection checker (`checkDOAnn` + `vcStmtGen_of_checkDOAnn`, discharging
  each 16-step unrolled block by `rfl` in 1 line)
- Sequential `if` auto-join & early-return combinators (`vcStmtListGen_if_join`,
  `vcStmtListGen_if_reg_none`, `vcStmtListGen_if_early`)
- Compact `FrozenCallSpec.of_vcFn_ro` + `FrozenCallSpec.to_contractSafe_ro` lifters
-/

namespace Zlib.Proof.BenchMethod2

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Adler32 Zlib.Proof

/-! ## 1. Register State, `vc_steps`, `Readable <-> ROByteBuf`, and Bitvector Helpers -/

private abbrev BV64 : Type := BitVec IntKind.u64.bits
private abbrev BV32 : Type := BitVec IntKind.u32.bits
private abbrev uLongTy : CTy := .typedef "uLong" (.int .u64)
private abbrev bytefElTy : CTy := .const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
private abbrev bytefPtrTy : CTy := .ptr bytefElTy
private abbrev zSizeTy : CTy := .typedef "z_size_t" (.int .u64)
private abbrev uIntTy : CTy := .typedef "uInt" (.int .u32)

private theorem valScalarTyped_int_same (ik : IntKind) (bv : BitVec ik.bits) :
    ValScalarTyped (.int ik) (.int ik bv) = True :=
  propext ⟨fun _ => trivial, fun _ => ⟨bv, rfl⟩⟩

private theorem valScalarTyped_typedef_int (nm : String) (ik : IntKind) (bv : BitVec ik.bits) :
    ValScalarTyped (.typedef nm (.int ik)) (.int ik bv) = True :=
  propext ⟨fun _ => trivial, fun _ => ⟨bv, rfl⟩⟩

private theorem int_tdiv_5552_16 : ((5552 : Int).tdiv 16) = 347 := rfl
private theorem bv_i32_16_toInt : (BitVec.ofInt IntKind.i32.bits 16).toInt = 16 := rfl
private theorem bv_i32_1_toInt : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := rfl
private theorem bv_i32_5552_toInt : (BitVec.ofInt IntKind.i32.bits 5552).toInt = 5552 := rfl
private theorem bv_u64_1_toNat : (BitVec.ofInt IntKind.u64.bits 1).toNat = 1 := rfl
private theorem bv_u64_16_toNat : (BitVec.ofInt IntKind.u64.bits 16).toNat = 16 := rfl
private theorem bv_u64_5552_toNat : (BitVec.ofInt IntKind.u64.bits 5552).toNat = 5552 := rfl

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, valScalarTyped_int_same, valScalarTyped_typedef_int,
    int_tdiv_5552_16, bv_i32_16_toInt, Int.reduceLE, Int.reduceLT, decide_true, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, valScalarTyped_int_same, valScalarTyped_typedef_int,
    int_tdiv_5552_16, bv_i32_16_toInt, Int.reduceLE, Int.reduceLT, decide_true, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, valScalarTyped_int_same, valScalarTyped_typedef_int,
    int_tdiv_5552_16, bv_i32_16_toInt, Int.reduceLE, Int.reduceLT, decide_true, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, valScalarTyped_int_same, valScalarTyped_typedef_int,
    int_tdiv_5552_16, bv_i32_16_toInt, Int.reduceLE, Int.reduceLT, decide_true, true_and, and_true]))

private def adlerState (m : Mem) (os : OSState) (nv : Val)
    (sv lv : BV64) (bufv : Val) (adv : BV64) : SymState :=
  { regs := [
      ("n", nv, .int .u32),
      ("sum2", .int .u64 sv, .int .u64),
      ("len", .int .u64 lv, zSizeTy),
      ("buf", bufv, bytefPtrTy),
      ("adler", .int .u64 adv, uLongTy)
    ]
    stack := []
    mem := m
    os := os }

private def regU64Nat (s : SymState) (x : String) : Nat :=
  match s.regs.lookup x with
  | some (.int .u64 bv, _) => bv.toNat
  | _ => 0

private def regU32Nat (s : SymState) (x : String) : Nat :=
  match s.regs.lookup x with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

private theorem readable_to_roByteBuf {m : Mem} {pb : BlockId} {poff : Int64} {n : Nat}
    (hr : Readable m (.ptr pb poff) n) :
    0 ≤ poff.toInt ∧ ROByteBuf m pb poff.toInt.toNat (poff.toInt.toNat + n) := by
  rcases hr with ⟨b', off', blk, hptr, hb, hin, hbytes⟩
  injection hptr with h1 h2; subst h1 h2
  obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
  refine ⟨h0, blk, hb, Nat.le_add_right _ _, hsz, fun i hlo hhi => ?_⟩
  have heq : poff.toInt.toNat + (i - poff.toInt.toNat) = i := by omega
  exact heq ▸ hbytes (i - poff.toInt.toNat) (by omega)

private theorem roByteBuf_narrow {m : Mem} {b : BlockId} {lo lo' hi : Nat}
    (h : ROByteBuf m b lo hi) (h1 : lo ≤ lo') (h2 : lo' ≤ hi) :
    ROByteBuf m b lo' hi := by
  rcases h with ⟨blk, hb, _, hsz, hc⟩
  exact ⟨blk, hb, h2, hsz, fun i hlo hhi => hc i (Nat.le_trans h1 hlo) hhi⟩

private theorem bv64_dec_toNat {lv : BV64} (hne : lv ≠ 0) :
    0 < lv.toNat ∧ (lv + BitVec.ofInt IntKind.u64.bits (-1)).toNat = lv.toNat - 1 := by
  have hpos : 0 < lv.toNat := Nat.pos_of_ne_zero (fun h0 => hne (BitVec.eq_of_toNat_eq h0))
  have hlt : lv.toNat < 2 ^ 64 := lv.isLt
  have hm1 : (BitVec.ofInt IntKind.u64.bits (-1)).toNat = 2 ^ 64 - 1 := rfl
  have hpow : 2 ^ IntKind.u64.bits = 2 ^ 64 := rfl
  refine ⟨hpos, ?_⟩
  rw [BitVec.toNat_add, hm1, hpow]
  have heq : lv.toNat + (2 ^ 64 - 1) = (lv.toNat - 1) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_dec_toNat {nv : BV32} (hpos : 0 < nv.toNat) :
    (nv + BitVec.ofInt IntKind.u32.bits (-1)).toNat = nv.toNat - 1 := by
  have hlt : nv.toNat < 2 ^ 32 := nv.isLt
  have hm1 : (BitVec.ofInt IntKind.u32.bits (-1)).toNat = 2 ^ 32 - 1 := rfl
  have hpow : 2 ^ IntKind.u32.bits = 2 ^ 32 := rfl
  rw [BitVec.toNat_add, hm1, hpow]
  have heq : nv.toNat + (2 ^ 32 - 1) = (nv.toNat - 1) + 2 ^ 32 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_sub_small_toNat (lv : BV64) {d : Nat}
    (hd : d < 2 ^ 64) (hle : d ≤ lv.toNat) :
    (lv - BitVec.ofNat IntKind.u64.bits d).toNat = lv.toNat - d := by
  have hlt : lv.toNat < 2 ^ 64 := lv.isLt
  have hpow : 2 ^ IntKind.u64.bits = 2 ^ 64 := rfl
  have hdn : (BitVec.ofNat IntKind.u64.bits d).toNat = d := by
    rw [BitVec.toNat_ofNat, hpow]; exact Nat.mod_eq_of_lt hd
  rw [BitVec.toNat_sub, hdn, hpow]
  have heq : 2 ^ 64 - d + lv.toNat = (lv.toNat - d) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem base_u64_ne_zero :
    ((BitVec.ofInt IntKind.u64.bits ((BitVec.ofInt IntKind.u32.bits 65521).toNat : Int)).toNat : Int) ≠ 0 := by
  simp [IntKind.bits, BitVec.ofInt_ofNat]

private theorem castVal_uLong_self (m' : Mem) (bv : BV64) :
    Sem.castVal m' uLongTy (.int .u64 bv) = some (.int .u64 bv) := by
  rw [castVal_unqual]
  exact C99.Proof.castVal_int_self m' .u64 bv

/-! ## 2. Structural `DO16` Checker & Control-Flow Combinators -/

private theorem vcStmtListGen_if_early {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {c : CExpr} {t : AnnStmt} {rest : List AnnStmt} (P : Prop)
    (hc : vcExprR prog cfg contracts baseEnv s [] [] c fun vc _ s1 _ _ =>
      s1 = s ∧ vcTruthy vc = some P)
    (ht : P → vcStmtGen strict prog cfg contracts baseEnv retTy
      { k with normal := fun _ => False, onGoto := fun _ _ => False } s t)
    (hf : ¬ P → vcStmtListGen strict prog cfg contracts baseEnv retTy k s rest) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (.ifStmt c t none :: rest) := by
  cases s with
  | mk r stk m os =>
    cases rest with
    | nil =>
      rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
      refine vcExprR_mono (fun vc _ s1 _ _ ⟨hs1, htr⟩ => ?_) hc
      subst hs1; unfold vcBranch; rw [htr]
      exact ⟨fun hp => vcStmtGen_mono (k1 := { k with normal := fun _ => False, onGoto := fun _ _ => False })
        ⟨fun _ hf0 => False.elim hf0, fun _ h => h, fun _ h => h,
          fun _ _ _ h => h, fun _ _ hf0 => False.elim hf0⟩ (ht hp),
        fun hnp => by simpa [vcStmtListGen_nil_mk] using hf hnp⟩
    | cons hd2 tl =>
      rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
      refine vcExprR_mono (fun vc _ s1 _ _ ⟨hs1, htr⟩ => ?_) hc
      subst hs1; unfold vcBranch; rw [htr]
      exact ⟨fun hp => vcStmtGen_mono (k1 := { k with normal := fun _ => False, onGoto := fun _ _ => False })
        ⟨fun _ hf0 => False.elim hf0, fun _ h => h, fun _ h => h,
          fun _ _ _ h => h, fun _ _ hf0 => False.elim hf0⟩ (ht hp), hf⟩

private def evalIdx? : Nat → CExpr → Option Nat
  | 0, _ => none
  | fuel + 1, .paren e => evalIdx? fuel e
  | _ + 1, .lit v .i32 _ _ _ => if 0 ≤ v && v < 100 then some v.toNat else none
  | fuel + 1, .binary .add e1 e2 => do
      let n1 ← evalIdx? fuel e1
      let n2 ← evalIdx? fuel e2
      if n1 + n2 < 100 then some (n1 + n2) else none
  | _ + 1, _ => none

private theorem vcExprR_evalIdx? {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} (s : SymState) (mv : List String) {fuel : Nat} {idx : CExpr} {k : Nat}
    (he : evalIdx? fuel idx = some k) :
    k < 100 ∧
    vcExprR prog cfg contracts baseEnv s mv [] idx fun iv rty s2 mv2 mh2 =>
      rty = .int .i32 ∧ s2 = s ∧ mv2 = mv ∧ mh2 = [] ∧ Sem.valAsInt? iv = some (.i32, (k : Int)) := by
  induction fuel generalizing idx k s mv with
  | zero => cases he
  | succ fuel ih =>
    cases idx <;> try (unfold evalIdx? at he; cases he)
    case paren e =>
      unfold evalIdx? at he
      obtain ⟨hk, hvc⟩ := ih s mv he
      exact ⟨hk, by cases s; rw [vcExprR_paren_mk]; exact hvc⟩
    case lit v ik sfx rad sym =>
      cases ik <;> try (unfold evalIdx? at he; cases he)
      unfold evalIdx? at he
      split at he
      · next hb =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        injection he with he; subst he
        refine ⟨by omega, ?_⟩
        cases s; rw [vcExprR_lit_mk]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        unfold Sem.ofIntCast Sem.valAsInt?
        simp only [IntKind.bits, IntKind.signed, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
        omega
      · cases he
    case binary op e1 e2 =>
      cases op <;> try (unfold evalIdx? at he; cases he)
      unfold evalIdx? at he
      cases h1 : evalIdx? fuel e1 with
      | none => rw [h1] at he; cases he
      | some n1 =>
        cases h2 : evalIdx? fuel e2 with
        | none => rw [h1, h2] at he; cases he
        | some n2 =>
          rw [h1, h2] at he
          dsimp only [bind, Option.bind] at he
          split at he
          · next hsum =>
            injection he with he; subst he
            obtain ⟨_, hvc1⟩ := ih s mv h1
            obtain ⟨_, hvc2⟩ := ih s mv h2
            refine ⟨hsum, ?_⟩
            cases s; rw [vcExprR_binary_mk]
            refine vcExprR_mono (fun iv1 t1 s1 mv1 mh1 ⟨ht1, hs1, hmv1, hmh1, hiv1⟩ => ?_) hvc1
            subst ht1 hs1 hmv1 hmh1
            refine vcExprR_mono (fun iv2 t2 s2 mv2 mh2 ⟨ht2, hs2, hmv2, hmh2, hiv2⟩ => ?_) hvc2
            subst ht2 hs2 hmv2 hmh2
            cases iv1 with
            | «int» ik1 bv1 =>
              simp only [Sem.valAsInt?, Option.some.injEq, Prod.mk.injEq] at hiv1
              rcases hiv1 with ⟨rfl, hbv1⟩
              simp only [IntKind.signed, ↓reduceIte] at hbv1
              cases iv2 with
              | «int» ik2 bv2 =>
                simp only [Sem.valAsInt?, Option.some.injEq, Prod.mk.injEq] at hiv2
                rcases hiv2 with ⟨rfl, hbv2⟩
                simp only [IntKind.signed, ↓reduceIte] at hbv2
                rw [vcBinary_int_mk]
                simp only [intKind?_int, vcBinaryIntCont_some, beq_self_eq_true, Bool.and_self,
                  ↓reduceIte, show (BinOp.add == .shl || BinOp.add == .shr) = false from rfl,
                  Bool.false_eq_true, usualArith_i32_i32, valIntNum, IntKind.signed,
                  vcArithBody_i32, bitVec_ofInt_toInt, true_and]
                rw [hbv1, hbv2]
                have hin : IntKind.i32.inRange ((n1 : Int) + (n2 : Int)) = true := by
                  unfold IntKind.inRange IntKind.minVal IntKind.maxVal IntKind.bits IntKind.signed
                  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                  omega
                refine ⟨hin, ?_⟩
                simp only [Sem.valAsInt?, IntKind.signed, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq, true_and]
                have hpow32 : 2 ^ IntKind.i32.bits = 4294967296 := rfl
                rw [BitVec.toInt_add, hbv1, hbv2, hpow32, Int.bmod_eq_of_le (by omega) (by omega)]
                omega
              | _ => simp [Sem.valAsInt?] at hiv2
            | _ => simp [Sem.valAsInt?] at hiv1
          · cases he

private def isBufExpr : Nat → CExpr → Bool
  | 0, _ => false
  | _ + 1, .var x => x == "buf"
  | fuel + 1, .paren e => isBufExpr fuel e
  | _ + 1, _ => false

private theorem vcExprR_isBufExpr_eq {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : CExpr} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {fuel : Nat} (hb : isBufExpr fuel b = true) :
    vcExprR prog cfg contracts baseEnv s mv mh b K =
      vcExprR prog cfg contracts baseEnv s mv mh (.var "buf") K := by
  induction fuel generalizing b with
  | zero => cases hb
  | succ fuel ih =>
    cases b <;> try (unfold isBufExpr at hb; cases hb)
    case var nm =>
      unfold isBufExpr at hb
      simp only [beq_iff_eq] at hb
      subst hb; rfl
    case paren inner =>
      unfold isBufExpr at hb
      cases s
      rw [vcExprR_paren_mk]
      exact ih hb

private def checkDOLeaf (avail : Nat) : AnnStmt → AnnStmt → Bool
  | .expr (.assign .addEq (.var a1) (.index b idx)),
    .expr (.assign .addEq (.var s2) (.var a2)) =>
    (a1 == "adler") && (s2 == "sum2") && (a2 == "adler") && isBufExpr 8 b &&
      match evalIdx? 8 idx with
      | some d => decide (d < avail)
      | none => false
  | _, _ => false

private def checkDOAnn : Nat → Nat → AnnStmt → Bool
  | 0, _, _ => false
  | fuel + 1, avail, .block [s1, s2] =>
    checkDOLeaf avail s1 s2 || (checkDOAnn fuel avail s1 && checkDOAnn fuel avail s2)
  | _ + 1, _, _ => false

private theorem vcStmtGen_of_checkDOLeaf {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64}
    {pb : BlockId} {poff : Int64} {adv : BV64} {lo hi pos avail : Nat}
    {s1 s2 : AnnStmt}
    (hl : checkDOLeaf avail s1 s2 = true)
    (hbuf : ROByteBuf m pb lo hi)
    (hoff : poff.toInt = (pos : Int))
    (hlo : lo ≤ pos) (hhi : pos + avail ≤ hi)
    (k : ContPost)
    (hk : ∀ adv' sv', k.normal (adlerState m os nv sv' lv (.ptr pb poff) adv')) :
    vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy k
      (adlerState m os nv sv lv (.ptr pb poff) adv) (.block [s1, s2]) := by
  cases s1 <;> try cases hl
  next e1 =>
  cases e1 <;> try cases hl
  next op1 lhs1 rhs1 =>
  cases op1 <;> try cases hl
  cases lhs1 <;> try cases hl
  next a1 =>
  cases rhs1 <;> try cases hl
  next b idx =>
  cases s2 <;> try cases hl
  next e2 =>
  cases e2 <;> try cases hl
  next op2 lhs2 rhs2 =>
  cases op2 <;> try cases hl
  cases lhs2 <;> try cases hl
  next s2n =>
  cases rhs2 <;> try cases hl
  next a2 =>
  unfold checkDOLeaf at hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  rcases hl with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩, hidx_m⟩
  cases he : evalIdx? 8 idx with
  | none => simp [he] at hidx_m
  | some d =>
    simp only [he, decide_eq_true_eq] at hidx_m
    let s0 := adlerState m os nv sv lv (.ptr pb poff) adv
    have hidx := (vcExprR_evalIdx? (prog := prog) (cfg := zlibPointerConfig)
      (contracts := contracts) (baseEnv := baseEnv) s0 [] he).2
    have hrew : ∀ K,
        vcExprR prog zlibPointerConfig contracts baseEnv s0 [] [] (.index b idx) K =
        vcExprR prog zlibPointerConfig contracts baseEnv s0 [] [] (.index (.var "buf") idx) K := by
      intro K
      conv => lhs; unfold vcExprR; rw [vcExprR_isBufExpr_eq hb]
      conv => rhs; unfold vcExprR
    dsimp only [adlerState]
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
      vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, vcDiscardAssignVarCont_some]
    change vcExprR prog zlibPointerConfig contracts baseEnv s0 [] [] (.index b idx) _
    rw [hrew]
    refine hbuf.vcExprR_index_var_u8 (pos := pos) (k := d) rfl rfl (by decide) rfl rfl
      hoff (by omega) (by omega) rfl
      (vcExprR_mono (fun _ _ _ _ _ ⟨_, h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩) hidx) ?_
    dsimp only [s0, adlerState]
    vc_steps
    vc_steps
    exact hk _ _

private theorem vcStmtGen_of_checkDOAnn {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64}
    {pb : BlockId} {poff : Int64} {adv : BV64} {lo hi pos avail fuel : Nat} {stmt : AnnStmt}
    (hc : checkDOAnn fuel avail stmt = true)
    (hbuf : ROByteBuf m pb lo hi)
    (hoff : poff.toInt = (pos : Int))
    (hlo : lo ≤ pos) (hhi : pos + avail ≤ hi) :
    ∀ k : ContPost,
      (∀ adv' sv', k.normal (adlerState m os nv sv' lv (.ptr pb poff) adv')) →
      vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy k
        (adlerState m os nv sv lv (.ptr pb poff) adv) stmt := by
  induction fuel generalizing stmt sv adv with
  | zero => cases hc
  | succ fuel ih =>
    cases stmt <;> try (unfold checkDOAnn at hc; cases hc)
    case block stmts =>
      rcases stmts with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩ <;> try (unfold checkDOAnn at hc; cases hc)
      unfold checkDOAnn at hc
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with hleaf | ⟨hc1, hc2⟩
      · intro k hk
        exact vcStmtGen_of_checkDOLeaf hleaf hbuf hoff hlo hhi k hk
      · intro k hk
        dsimp only [adlerState]
        rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
        change vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy _
          (adlerState m os nv sv lv (.ptr pb poff) adv) s1
        refine ih hc1 _ (fun adv1 sv1 => ?_)
        dsimp only [contPost_normal_mk]
        rw [vcStmtListGen_singleton_mk]
        change vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy _
          (adlerState m os nv sv1 lv (.ptr pb poff) adv1) s2
        refine ih hc2 _ (fun adv2 sv2 => ?_)
        dsimp only [contPost_normal_mk, adlerState, symState_exitBlock_mk,
          List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero,
          List.map_nil, freeStack_nil]
        exact hk adv2 sv2

private theorem vc_init_sum2_adler {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {m : Mem} {os : OSState}
    {lv : BV64} {bufv : Val} {adv : BV64} {rest : List AnnStmt}
    (hcont : ∀ sv0 adv0, vcStmtListGen true prog zlibPointerConfig contracts baseEnv retTy k
      (adlerState m os .undef sv0 lv bufv adv0) rest) :
    vcStmtListGen true prog zlibPointerConfig contracts baseEnv retTy k
      { regs := [
          ("n", .undef, .int .u32),
          ("sum2", .undef, .int .u64),
          ("len", .int .u64 lv, zSizeTy),
          ("buf", bufv, bytefPtrTy),
          ("adler", .int .u64 adv, uLongTy)
        ],
        stack := [], mem := m, os := os }
      (.expr (.assign .eq (.var "sum2")
          (.binary .bitAnd (.paren (.binary .shr (.var "adler") (.lit 16 .i32 .none .dec none)))
            (.lit 65535 .i32 .none .hex none))) ::
       .expr (.assign .andEq (.var "adler") (.lit 65535 .i32 .none .hex none)) :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_steps
  cases rest with
  | nil =>
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    vc_steps
    simpa [adlerState, vcStmtListGen_nil_mk] using hcont _ _
  | cons hd tl =>
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    vc_steps
    exact hcont _ _

/-- Reusable 1-line join combinator for `if (adler >= BASE) adler -= BASE; rest`. -/
private theorem vc_if_ge_sub_adler {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {m : Mem} {os : OSState}
    {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {s1 s2 : LitSuffix} {r1 r2 : LitRadix} {y1 y2 : Option String} {rest : List AnnStmt}
    (hcont : ∀ adv', vcStmtListGen true prog zlibPointerConfig contracts baseEnv retTy k
      (adlerState m os nv sv lv bufv adv') rest) :
    vcStmtListGen true prog zlibPointerConfig contracts baseEnv retTy k
      (adlerState m os nv sv lv bufv adv)
      (.ifStmt (.binary .ge (.var "adler") (.lit 65521 .u32 s1 r1 y1))
        (.expr (.assign .subEq (.var "adler") (.lit 65521 .u32 s2 r2 y2))) none :: rest) := by
  let b64 : BV64 := BitVec.ofInt IntKind.u64.bits ((BitVec.ofInt IntKind.u32.bits 65521).toNat : Int)
  let P : Prop := (if Sem.cmpOrd .ge (adv.toNat : Int) (b64.toNat : Int) then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0
  refine vcStmtListGen_if_reg_none (x := "adler") (P := P)
    (vt := .int .u64 (adv - b64)) (vf := .int .u64 adv) (ty := uLongTy)
    rfl ?_ ?_ ?_
  · dsimp only [adlerState]; vc_steps; rfl
  · intro _
    dsimp only [adlerState, kJoinOf]
    vc_steps
  · have hite : (if P then Val.int .u64 (adv - b64) else Val.int .u64 adv) =
        Val.int .u64 (if P then adv - b64 else adv) := by by_cases hP : P <;> simp [hP]
    rw [hite]
    exact hcont _

/-- Reusable 1-line join combinator for `if (sum2 >= BASE) sum2 -= BASE; rest`. -/
private theorem vc_if_ge_sub_sum2 {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {m : Mem} {os : OSState}
    {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {s1 s2 : LitSuffix} {r1 r2 : LitRadix} {y1 y2 : Option String} {rest : List AnnStmt}
    (hcont : ∀ sv', vcStmtListGen true prog zlibPointerConfig contracts baseEnv retTy k
      (adlerState m os nv sv' lv bufv adv) rest) :
    vcStmtListGen true prog zlibPointerConfig contracts baseEnv retTy k
      (adlerState m os nv sv lv bufv adv)
      (.ifStmt (.binary .ge (.var "sum2") (.lit 65521 .u32 s1 r1 y1))
        (.expr (.assign .subEq (.var "sum2") (.lit 65521 .u32 s2 r2 y2))) none :: rest) := by
  let b64 : BV64 := BitVec.ofInt IntKind.u64.bits ((BitVec.ofInt IntKind.u32.bits 65521).toNat : Int)
  let P : Prop := (if Sem.cmpOrd .ge (sv.toNat : Int) (b64.toNat : Int) then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0
  refine vcStmtListGen_if_reg_none (x := "sum2") (P := P)
    (vt := .int .u64 (sv - b64)) (vf := .int .u64 sv) (ty := .int .u64)
    rfl ?_ ?_ ?_
  · dsimp only [adlerState]; vc_steps; rfl
  · intro _
    dsimp only [adlerState, kJoinOf]
    vc_steps
  · have hite : (if P then Val.int .u64 (sv - b64) else Val.int .u64 sv) =
        Val.int .u64 (if P then sv - b64 else sv) := by by_cases hP : P <;> simp [hP]
    rw [hite]
    exact hcont _

private theorem vc_mod_adler {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {s1 : LitSuffix} {r1 : LitRadix} {y1 : Option String} {K : SymState → Prop}
    (hk : ∀ adv', K (adlerState m os nv sv lv bufv adv')) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv bufv adv) [] []
      (.assign .modEq (.var "adler") (.lit 65521 .u32 s1 r1 y1)) (fun s' _ _ => K s') := by
  dsimp only [adlerState]
  vc_steps
  exact ⟨base_u64_ne_zero, hk _⟩

private theorem vc_mod_sum2 {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {s1 : LitSuffix} {r1 : LitRadix} {y1 : Option String} {K : SymState → Prop}
    (hk : ∀ sv', K (adlerState m os nv sv' lv bufv adv)) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv bufv adv) [] []
      (.assign .modEq (.var "sum2") (.lit 65521 .u32 s1 r1 y1)) (fun s' _ _ => K s') := by
  dsimp only [adlerState]
  vc_steps
  exact ⟨base_u64_ne_zero, hk _⟩

private theorem vc_return_adler_sum2 {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {k : ContPost} {m : Mem} {os : OSState}
    {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    (hret : ∀ rv : BV64, k.onReturn (.int .u64 rv) m os) :
    vcStmtGen true prog zlibPointerConfig contracts baseEnv uLongTy k
      (adlerState m os nv sv lv bufv adv)
      (.returnStmt (some (.binary .bitOr (.var "adler")
        (.paren (.binary .shl (.var "sum2") (.lit 16 .i32 .none .dec none)))))) := by
  dsimp only [adlerState]
  vc_steps
  exact hret _

/-! ## 3. Loop Invariants & Reusable Loop Proofs for `adler32_z` -/

private def byteLoopInv (s0 : SymState) (k : Nat) (s : SymState) : Prop :=
  ∃ (nv : Val) (sv lv : BV64) (bufv : Val) (adv : BV64),
    s = adlerState s0.mem s0.os nv sv lv bufv adv ∧
    lv.toNat = k ∧
    (0 < k → ∃ (pb : BlockId) (poff : Int64) (pos hi : Nat),
      bufv = .ptr pb poff ∧ poff.toInt = (pos : Int) ∧
      pos + k ≤ hi ∧ ROByteBuf s0.mem pb pos hi)

private def chunkLoopInv (s0 : SymState) (k : Nat) (s : SymState) : Prop :=
  ∃ (nv : Val) (sv lv : BV64) (pb : BlockId) (poff : Int64) (pos hi : Nat) (adv : BV64),
    s = adlerState s0.mem s0.os nv sv lv (.ptr pb poff) adv ∧
    lv.toNat = k ∧
    poff.toInt = (pos : Int) ∧
    pos + k ≤ hi ∧
    ROByteBuf s0.mem pb pos hi

private def nmaxDoInv (s0 : SymState) (k : Nat) (s : SymState) : Prop :=
  ∃ (nv : BV32) (sv lv : BV64) (pb : BlockId) (poff : Int64) (pos hi : Nat) (adv : BV64),
    s = adlerState s0.mem s0.os (.int .u32 nv) sv lv (.ptr pb poff) adv ∧
    lv.toNat = regU64Nat s0 "len" ∧
    nv.toNat = k ∧ 1 ≤ k ∧ k ≤ 347 ∧
    poff.toInt = (pos : Int) ∧
    pos + 16 * k + lv.toNat ≤ hi ∧
    ROByteBuf s0.mem pb pos hi

private def adler32ZAnnCfg : AnnConfig where
  loops
    | 0 | 4 => some { inv := byteLoopInv, meas := fun s => regU64Nat s "len" }
    | 1 | 3 => some { inv := chunkLoopInv, meas := fun s => regU64Nat s "len" }
    | 2 => some { inv := nmaxDoInv, meas := fun s => regU32Nat s "n" }
    | _ => none

private def adler32ZAnn : AnnStmt :=
  annotateCStmt adler32ZAnnCfg adler32TU_fn_adler32_z.body

private theorem adler32ZAnn_erase :
    adler32ZAnn.erase = adler32TU_fn_adler32_z.body :=
  erase_annotateCStmt adler32ZAnnCfg adler32TU_fn_adler32_z.body

private theorem vcExprR_postDec_len {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u64 lv) zSizeTy
      (adlerState m os nv sv (lv + BitVec.ofInt IntKind.u64.bits (-1)) bufv adv) ["len"] []) :
    vcExprR prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv bufv adv) [] [] (.incDec .postDec (.var "len")) K := by
  dsimp only [adlerState]
  vc_steps
  exact hk

private theorem vcExprR_preDec_n {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : BV32} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u32 (nv + BitVec.ofInt IntKind.u32.bits (-1))) (.int .u32)
      (adlerState m os (.int .u32 (nv + BitVec.ofInt IntKind.u32.bits (-1))) sv lv bufv adv) ["n"] []) :
    vcExprR prog zlibPointerConfig contracts baseEnv
      (adlerState m os (.int .u32 nv) sv lv bufv adv) [] [] (.incDec .preDec (.var "n")) K := by
  dsimp only [adlerState]
  vc_steps
  exact hk

private theorem vcExprR_var_len {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u64 lv) (.int .u64) (adlerState m os nv sv lv bufv adv) [] []) :
    vcExprR prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv bufv adv) [] [] (.var "len") K := by
  dsimp only [adlerState]
  vc_steps
  exact hk

private theorem vcExprR_ge_5552_len {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .i32 (if decide ((lv.toNat : Int) ≥ 5552) then 1 else 0)) (.int .i32)
      (adlerState m os nv sv lv bufv adv) [] []) :
    vcExprR prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv bufv adv) [] []
      (.binary .ge (.var "len") (.lit 5552 .i32 .none .dec none)) K := by
  dsimp only [adlerState] at hk ⊢
  vc_steps
  have hc : ((5552 : Nat) : Int) = 5552 := rfl
  simpa only [Sem.cmpOrd, bv_i32_5552_toInt, bv_u64_5552_toNat, hc] using hk

private theorem vcExprR_ge_16_len {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .i32 (if decide ((lv.toNat : Int) ≥ 16) then 1 else 0)) (.int .i32)
      (adlerState m os nv sv lv bufv adv) [] []) :
    vcExprR prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv bufv adv) [] []
      (.binary .ge (.var "len") (.lit 16 .i32 .none .dec none)) K := by
  dsimp only [adlerState] at hk ⊢
  vc_steps
  have hc : ((16 : Nat) : Int) = 16 := rfl
  simpa only [Sem.cmpOrd, bv_u64_16_toNat, hc] using hk

private theorem vcExprR_lt_16_len {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .i32 (if decide ((lv.toNat : Int) < 16) then 1 else 0)) (.int .i32)
      (adlerState m os nv sv lv bufv adv) [] []) :
    vcExprR prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv bufv adv) [] []
      (.binary .lt (.var "len") (.lit 16 .i32 .none .dec none)) K := by
  dsimp only [adlerState] at hk ⊢
  vc_steps
  have hc : ((16 : Nat) : Int) = 16 := rfl
  simpa only [Sem.cmpOrd, bv_u64_16_toNat, hc] using hk

private theorem vc_subEq_len {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {c : Int} {K : SymState → Prop}
    (hk : K (adlerState m os nv sv
      (lv - BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits c).toInt) bufv adv)) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv bufv adv) [] []
      (.assign .subEq (.var "len") (.lit c .i32 .none .dec none)) (fun s' _ _ => K s') := by
  dsimp only [adlerState]
  vc_steps
  exact hk

private theorem vc_assign_n_347 {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {K : SymState → Prop}
    (hk : K (adlerState m os (.int .u32 (BitVec.ofInt IntKind.u32.bits 347)) sv lv bufv adv)) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv bufv adv) [] []
      (.assign .eq (.var "n") (.binary .div (.lit 5552 .i32 .none .dec none) (.lit 16 .i32 .none .dec none)))
      (fun s' _ _ => K s') := by
  dsimp only [adlerState]
  vc_steps
  exact ⟨by decide, hk⟩

private theorem vc_addEq_adler_buf0 {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {pb : BlockId} {poff : Int64} {adv : BV64}
    {hi : Nat}
    (hro : ROByteBuf m pb poff.toInt.toNat hi)
    (h0 : 0 ≤ poff.toInt) (hhi : poff.toInt.toNat < hi)
    {K : SymState → Prop}
    (hk : ∀ adv', K (adlerState m os nv sv lv (.ptr pb poff) adv')) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv (.ptr pb poff) adv) [] []
      (.assign .addEq (.var "adler") (.index (.var "buf") (.lit 0 .i32 .none .dec none)))
      (fun s' _ _ => K s') := by
  dsimp only [adlerState]
  rw [vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, vcDiscardAssignVarCont_some]
  refine hro.vcExprR_index_var_u8 (x := "buf") (mv := []) (pty := bytefPtrTy) (el := bytefElTy)
    (pos := poff.toInt.toNat) (k := 0) (ik := .i32)
    rfl rfl (by decide) rfl rfl (by omega) (by omega) (by omega) rfl
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩) ?_
  vc_steps
  exact hk _

private theorem vc_addEq_sum2_adler {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {nv : Val} {sv lv : BV64} {bufv : Val} {adv : BV64}
    {K : SymState → Prop}
    (hk : ∀ sv', K (adlerState m os nv sv' lv bufv adv)) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv
      (adlerState m os nv sv lv bufv adv) [] []
      (.assign .addEq (.var "sum2") (.var "adler")) (fun s' _ _ => K s') := by
  dsimp only [adlerState]
  vc_steps
  exact hk _

private theorem vc_byteLoop {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {k : ContPost} {m : Mem} {os : OSState}
    {nv0 : Val} {sv0 lv0 : BV64} {bufv0 : Val} {adv0 : BV64}
    (hbuf0 : 0 < lv0.toNat → ∃ (pb : BlockId) (poff : Int64) (pos hi : Nat),
      bufv0 = .ptr pb poff ∧ poff.toInt = (pos : Int) ∧
      pos + lv0.toNat ≤ hi ∧ ROByteBuf m pb pos hi)
    (hcont : ∀ nv' sv' lv' bufv' adv',
      k.normal (adlerState m os nv' sv' lv' bufv' adv')) :
    vcStmtGen true prog zlibPointerConfig contracts baseEnv uLongTy k
      (adlerState m os nv0 sv0 lv0 bufv0 adv0)
      (.whileLoop (.incDec .postDec (.var "len"))
        (.block [
          .expr (.assign .addEq (.var "adler") (.deref (.incDec .postInc (.var "buf")))),
          .expr (.assign .addEq (.var "sum2") (.var "adler"))
        ])
        byteLoopInv (fun s => regU64Nat s "len")) := by
  refine vcStmtGen_whileLoop_intro
    ⟨nv0, sv0, lv0, bufv0, adv0, rfl, rfl, hbuf0⟩
    (fun rem s1 ⟨nv, sv, lv, bufv, adv, hs1, hlv, hbr⟩ => ?_)
  subst hs1
  refine vcExprR_postDec_len ?_
  dsimp only [vcBranch, vcTruthy]
  refine ⟨fun hne => ?_, fun _ => hcont nv sv _ bufv adv⟩
  obtain ⟨hpos, hdec⟩ := bv64_dec_toNat hne
  obtain ⟨pb, poff, pos, hi, rfl, hoff, hhi, hro⟩ := hbr (hlv ▸ hpos)
  have hro_m : ROByteBuf m pb pos hi := hro
  dsimp only [adlerState]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
    vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, vcDiscardAssignVarCont_some]
  refine hro_m.vcExprR_deref_postInc_var_u8
    (s := adlerState m os nv sv (lv + BitVec.ofInt IntKind.u64.bits (-1)) (.ptr pb poff) adv)
    (x := "buf") (mv := []) (pty := bytefPtrTy) (el := bytefElTy)
    rfl rfl rfl rfl (by decide) rfl hoff (Nat.le_refl _) (by omega) ?_
  dsimp only [adlerState]
  vc_steps
  vc_steps
  simp only [List.mem_cons, List.not_mem_nil, String.reduceEq, or_false, not_false_eq_true, true_and,
    regU64Nat, RegEnv.lookup_cons, beq_iff_eq, ↓reduceIte]
  refine ⟨by omega, nv, _, lv + BitVec.ofInt IntKind.u64.bits (-1),
    .ptr pb (Int64.ofInt (poff.toInt + 1)), _, rfl, rfl, fun _ => ?_⟩
  exact ⟨pb, _, pos + 1, hi, rfl, hro_m.int64_add_toInt (k := 1) hoff (by omega),
    by omega, roByteBuf_narrow hro_m (by omega) (by omega)⟩

/-! ## 4. `adler32_z` End-to-End `vcFn`, `FrozenCallSpec`, and `ContractSafe` -/

def Adler32ZPre (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (adler : BV64) (buf : Val) (len : BV64),
    args = [.int .u64 adler, buf, .int .u64 len] ∧
    (buf = .null ∨ ∃ pb poff, buf = .ptr pb poff) ∧
    (len.toNat = 1 → Readable m buf 1) ∧
    (len.toNat ≠ 1 → buf = .null ∨ len.toNat = 0 ∨ Readable m buf len.toNat)

def Adler32Ret (_args : List Val) (rv : Val) : Prop :=
  ∃ bv : BV64, rv = .int .u64 bv

theorem adler32_z_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (ext : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig ext)
      adler32TU_fn_adler32_z adler32ZAnn
      Adler32ZPre
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ Adler32Ret args rv) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨adler, buf, len, rfl, hbuf_ptr, hr1, hrneq⟩
  have hret_ok : ∀ rv : BV64,
      MemBlocksUnchanged m m ∧ os = os ∧ Adler32Ret [.int .u64 adler, buf, .int .u64 len] (.int .u64 rv) :=
    fun rv => ⟨MemBlocksUnchanged.refl m, rfl, rv, rfl⟩
  simp only [adler32TU_fn_adler32_z, adler32ZAnn, adler32ZAnnCfg,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  vc_zlib_env h
  -- Declarations `sum2`, `n`, and initial `sum2 = (adler >> 16) & 0xffff; adler &= 0xffff;`
  dsimp only [fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk,
    vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val, IntKind.bytes, IntKind.align, IntKind.bits]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val, IntKind.bytes, IntKind.align, IntKind.bits]
  refine ⟨by decide, by decide, rfl, ?_⟩
  refine vc_init_sum2_adler (fun sv0 adv0 => ?_)
  -- Branch 1: `if (len == 1)`
  refine vcStmtListGen_if_early _ (by dsimp only [adlerState]; vc_steps; rfl)
    (fun hlen1 => ?_) (fun hlen_ne1 => ?_)
  · -- `len == 1`
    have hl1 : len.toNat = 1 := by
      rw [bv_i32_1_toInt, bv_u64_1_toNat] at hlen1
      split at hlen1
      · rename_i hc
        simp only [decide_eq_true_eq, beq_iff_eq] at hc
        omega
      · exact False.elim (hlen1 rfl)
    rcases hr1 hl1 with ⟨pb, poff, blk, hbp, hblk, hin, hbytes⟩
    subst hbp
    obtain ⟨h0, hro⟩ := readable_to_roByteBuf ⟨pb, poff, blk, rfl, hblk, hin, hbytes⟩
    -- `adler += buf[0];`
    dsimp only [adlerState]
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    change vcExprDiscard prog zlibPointerConfig _ _
      (adlerState m os .undef sv0 len (.ptr pb poff) adv0) [] [] _ _
    refine vc_addEq_adler_buf0 hro h0 (by omega) (fun adv1 => ?_)
    dsimp only [contPost_normal_mk]
    -- `if (adler >= BASE) adler -= BASE;`
    refine vc_if_ge_sub_adler (fun adv2 => ?_)
    -- `sum2 += adler;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vc_addEq_sum2_adler (fun sv1 => ?_)
    dsimp only [contPost_normal_mk]
    -- `if (sum2 >= BASE) sum2 -= BASE; return adler | (sum2 << 16);`
    refine vc_if_ge_sub_sum2 (fun sv2 => ?_)
    rw [vcStmtListGen_singleton_mk]
    exact vc_return_adler_sum2 hret_ok
  · -- `len != 1`
    have hl_ne1 : len.toNat ≠ 1 := by
      intro heq
      apply hlen_ne1
      rw [bv_i32_1_toInt, bv_u64_1_toNat, heq]
      decide
    -- Branch 2: `if (buf == Z_NULL) return 1L;`
    rcases hbuf_ptr with rfl | ⟨pb, poff, rfl⟩
    · refine vcStmtListGen_if_early ((1 : BitVec IntKind.i32.bits) ≠ 0)
        (by dsimp only [adlerState]; vc_steps; rfl)
        (fun _ => ?_) (fun hcontra => False.elim (hcontra (by decide)))
      dsimp only [adlerState]
      vc_steps
      exact ⟨MemBlocksUnchanged.refl m, _, rfl⟩
    · refine vcStmtListGen_if_early ((0 : BitVec IntKind.i32.bits) ≠ 0)
        (by dsimp only [adlerState]; vc_steps; rfl)
        (fun hcontra => False.elim (hcontra rfl)) (fun _ => ?_)
      -- Branch 3: `if (len < 16)`
      refine vcStmtListGen_if_early _ (vcExprR_lt_16_len ⟨rfl, rfl⟩)
        (fun hlt16 => ?_) (fun hge16 => ?_)
      · -- `len < 16`: `while (len--) ...; if (adler >= BASE) ...; MOD28(sum2); return ...;`
        dsimp only [adlerState]
        rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
        change vcStmtGen true prog zlibPointerConfig _ _ _ _
          (adlerState m os .undef sv0 len (.ptr pb poff) adv0) _
        refine vc_byteLoop
          (fun hpos => ?_)
          (fun nv' sv' lv' bufv' adv' => ?_)
        · rcases hrneq hl_ne1 with hnull | h0 | hrd
          · cases hnull
          · omega
          · obtain ⟨hp0, hro⟩ := readable_to_roByteBuf hrd
            exact ⟨pb, poff, poff.toInt.toNat, poff.toInt.toNat + len.toNat, rfl,
              by omega, Nat.le_refl _, hro⟩
        · dsimp only [contPost_normal_mk]
          refine vc_if_ge_sub_adler (fun adv2 => ?_)
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
          refine vc_mod_sum2 (fun sv2 => ?_)
          dsimp only [contPost_normal_mk]
          rw [vcStmtListGen_singleton_mk]
          exact vc_return_adler_sum2 hret_ok
      · -- `len >= 16`
        have hlen_ge16 : 16 ≤ len.toNat := by
          split at hge16
          · exact False.elim (hge16 (by decide))
          · rename_i hc
            simp only [decide_eq_true_eq] at hc
            omega
        have hrd_full : Readable m (.ptr pb poff) len.toNat := by
          rcases hrneq hl_ne1 with hnull | h0 | hrd
          · cases hnull
          · omega
          · exact hrd
        obtain ⟨hp0, hro0⟩ := readable_to_roByteBuf hrd_full
        -- Loop 1: `while (len >= NMAX)`
        rw [vcStmtListGen_cons_mk]
        refine vcStmtGen_whileLoop_intro
          (s0 := adlerState m os .undef sv0 len (.ptr pb poff) adv0)
          ⟨.undef, sv0, len, pb, poff, poff.toInt.toNat, poff.toInt.toNat + len.toNat, adv0,
            rfl, rfl, by omega, Nat.le_refl _, hro0⟩
          (fun rem1 s1 ⟨nv1, sv1, lv1, pb1, poff1, pos1, hi1, adv1, hs1, hlv1, hoff1, hhi1, hro1⟩ => ?_)
        subst hs1
        have hro1_m : ROByteBuf m pb1 pos1 hi1 := hro1
        refine vcExprR_ge_5552_len ?_
        dsimp only [vcBranch, vcTruthy]
        refine ⟨fun hge_nmax => ?_, fun _ => ?_⟩
        · -- Step of `while (len >= 5552)`
          have h5552 : 5552 ≤ lv1.toNat := by
            split at hge_nmax
            · rename_i hc
              simp only [decide_eq_true_eq] at hc
              omega
            · exact False.elim (hge_nmax rfl)
          dsimp only [adlerState]
          rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
          change vcExprDiscard prog zlibPointerConfig _ _
            (adlerState m os nv1 sv1 lv1 (.ptr pb1 poff1) adv1) [] [] _ _
          refine vc_subEq_len ?_
          dsimp only [contPost_normal_mk]
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
          refine vc_assign_n_347 ?_
          dsimp only [contPost_normal_mk]
          let lv2 : BV64 := lv1 - BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 5552).toInt
          let nv2 : BV32 := BitVec.ofInt IntKind.u32.bits 347
          have hlv2_nat : lv2.toNat = lv1.toNat - 5552 := by
            have hlv2_eq : lv2 = lv1 - BitVec.ofNat IntKind.u64.bits 5552 := rfl
            rw [hlv2_eq]
            exact bv64_sub_small_toNat lv1 (by decide) h5552
          have hnv2_347 : nv2.toNat = 347 := rfl
          -- Inner Loop 2: `do { DO16(buf); buf += 16; } while (--n);`
          rw [vcStmtListGen_cons_mk]
          change vcStmtGen true prog zlibPointerConfig _ _ _ _
            (adlerState m os (.int .u32 nv2) sv1 lv2 (.ptr pb1 poff1) adv1) _
          have hreg_n2 : regU32Nat (adlerState m os (.int .u32 nv2) sv1 lv2 (.ptr pb1 poff1) adv1) "n" = 347 := rfl
          refine vcStmtGen_doWhileLoop_intro
            (by
              rw [hreg_n2]
              exact ⟨nv2, sv1, lv2, pb1, poff1, pos1, hi1, adv1,
                rfl, rfl, hnv2_347, by decide, by decide, hoff1, by omega, hro1_m⟩)
            (fun rem2 s_do ⟨nvd, svd, lvd, pbd, poffd, posd, hid, advd,
              hsd, hlvd, hnvd, hd1, hd347, hoffd, hhid, hrod⟩ => ?_)
          subst hsd
          have hrod_m : ROByteBuf m pbd posd hid := hrod
          have hlvd_lv2 : lvd.toNat = lv2.toNat := hlvd
          dsimp only [adlerState]
          rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
          change vcStmtGen true prog zlibPointerConfig _ _ _ _
            (adlerState m os (.int .u32 nvd) svd lvd (.ptr pbd poffd) advd) _
          refine vcStmtGen_of_checkDOAnn (fuel := 6) (avail := 16) rfl
            hrod_m hoffd (Nat.le_refl _) (by omega) _ (fun advd' svd' => ?_)
          dsimp only [contPost_normal_mk]
          rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
          refine hrod_m.vcExprDiscard_addEq_var_u8
            (s := adlerState m os (.int .u32 nvd) svd' lvd (.ptr pbd poffd) advd')
            (x := "buf") (mv := []) (pty := bytefPtrTy) (el := bytefElTy) (k := 16)
            rfl rfl rfl rfl (by decide) hoffd (by omega) (by decide) ?_
          dsimp only [adlerState, symState_exitBlock_mk, List.length_cons, List.length_nil,
            Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil,
            RegEnv.set_cons, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
          change vcExprR prog zlibPointerConfig _ _
            (adlerState m os (.int .u32 nvd) svd' lvd (.ptr pbd (Int64.ofInt (poffd.toInt + 16))) advd')
            [] [] (.incDec .preDec (.var "n")) _
          refine vcExprR_preDec_n ?_
          dsimp only [vcBranch, vcTruthy]
          let nvd' : BV32 := nvd + BitVec.ofInt IntKind.u32.bits (-1)
          have hnvd'_nat : nvd'.toNat = nvd.toNat - 1 := bv32_dec_toNat (by omega)
          have hoffd' : (Int64.ofInt (poffd.toInt + 16)).toInt = ((posd + 16 : Nat) : Int) :=
            hrod_m.int64_add_toInt (k := 16) hoffd (by omega)
          have hrod' : ROByteBuf m pbd (posd + 16) hid :=
            roByteBuf_narrow hrod_m (by omega) (by omega)
          refine ⟨fun hnz => ?_, fun hz => ?_⟩
          · -- `--n != 0`: continue `do-while`
            have hpos' : 1 ≤ nvd'.toNat :=
              Nat.pos_of_ne_zero (fun h0 => hnz (BitVec.eq_of_toNat_eq h0))
            have hmeas_d : regU32Nat (adlerState m os (.int .u32 nvd') svd' lvd
                (.ptr pbd (Int64.ofInt (poffd.toInt + 16))) advd') "n" = nvd'.toNat := rfl
            rw [hmeas_d]
            exact ⟨by omega, nvd', svd', lvd, pbd, _, posd + 16, hid, advd',
              rfl, hlvd_lv2, rfl, hpos', by omega, hoffd', by omega, hrod'⟩
          · -- `--n == 0`: exit `do-while`, run `MOD(adler); MOD(sum2);`
            have hzero' : nvd'.toNat = 0 := by
              by_cases h0 : nvd'.toNat = 0
              · exact h0
              · exact False.elim (hz (fun heq => h0 (by
                  change (nvd + BitVec.ofInt IntKind.u32.bits (-1)).toNat = 0
                  rw [heq]; rfl)))
            have hk1 : nvd.toNat = 1 := by omega
            dsimp only [adlerState]
            rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
            change vcExprDiscard prog zlibPointerConfig _ _
              (adlerState m os (.int .u32 nvd') svd' lvd
                (.ptr pbd (Int64.ofInt (poffd.toInt + 16))) advd') [] [] _ _
            refine vc_mod_adler (fun adv_m => ?_)
            dsimp only [contPost_normal_mk]
            rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
            refine vc_mod_sum2 (fun sv_m => ?_)
            simp only [adlerState, symState_exitBlock_mk,
              List.length_cons, List.length_nil,
              Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
            change regU64Nat (adlerState m os (.int .u32 nvd') sv_m lvd
                (.ptr pbd (Int64.ofInt (poffd.toInt + 16))) adv_m) "len" < rem1 ∧
              chunkLoopInv (adlerState m os .undef sv0 len (.ptr pb poff) adv0)
                (regU64Nat (adlerState m os (.int .u32 nvd') sv_m lvd
                  (.ptr pbd (Int64.ofInt (poffd.toInt + 16))) adv_m) "len")
                (adlerState m os (.int .u32 nvd') sv_m lvd
                  (.ptr pbd (Int64.ofInt (poffd.toInt + 16))) adv_m)
            have hmeas_l : regU64Nat (adlerState m os (.int .u32 nvd') sv_m lvd
                (.ptr pbd (Int64.ofInt (poffd.toInt + 16))) adv_m) "len" = lvd.toNat := rfl
            rw [hmeas_l]
            exact ⟨by omega, .int .u32 nvd', sv_m, lvd, pbd, _, posd + 16, hid, adv_m,
              rfl, rfl, hoffd', by omega, hrod'⟩
        · -- Exit of Loop 1: `if (len) { while (len >= 16) ...; while (len--) ...; MOD(adler); MOD(sum2); } return ...;`
          refine vcStmtListGen_if_join
            (fun s' => ∃ nv' sv' lv' bufv' adv', s' = adlerState m os nv' sv' lv' bufv' adv')
            ?_ (fun s' ⟨nv', sv', lv', bufv', adv', hs'⟩ => ?_)
          · refine vcExprR_var_len ?_
            dsimp only [vcBranch, vcTruthy]
            refine ⟨fun _ => ?_, fun _ => ⟨nv1, sv1, lv1, .ptr pb1 poff1, adv1, rfl⟩⟩
            -- Loop 3: `while (len >= 16) { len -= 16; DO16(buf); buf += 16; }`
            dsimp only [adlerState]
            rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
            change vcStmtGen true prog zlibPointerConfig _ _ _ _
              (adlerState m os nv1 sv1 lv1 (.ptr pb1 poff1) adv1) _
            have hreg_l1 : regU64Nat (adlerState m os nv1 sv1 lv1 (.ptr pb1 poff1) adv1) "len" = lv1.toNat := rfl
            refine vcStmtGen_whileLoop_intro
              (by
                rw [hreg_l1]
                exact ⟨nv1, sv1, lv1, pb1, poff1, pos1, hi1, adv1, rfl, rfl, hoff1, hlv1.symm ▸ hhi1, hro1_m⟩)
              (fun rem3 s3 ⟨nv3, sv3, lv3, pb3, poff3, pos3, hi3, adv3,
                hs3, hlv3, hoff3, hhi3, hro3⟩ => ?_)
            subst hs3
            have hro3_m : ROByteBuf m pb3 pos3 hi3 := hro3
            refine vcExprR_ge_16_len ?_
            dsimp only [vcBranch, vcTruthy]
            refine ⟨fun hge16_3 => ?_, fun _ => ?_⟩
            · have h16_3 : 16 ≤ lv3.toNat := by
                split at hge16_3
                · rename_i hc
                  simp only [decide_eq_true_eq] at hc
                  omega
                · exact False.elim (hge16_3 rfl)
              dsimp only [adlerState]
              rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
              change vcExprDiscard prog zlibPointerConfig _ _
                (adlerState m os nv3 sv3 lv3 (.ptr pb3 poff3) adv3) [] [] _ _
              refine vc_subEq_len ?_
              dsimp only [contPost_normal_mk]
              let lv4 : BV64 := lv3 - BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 16).toInt
              have hlv4_nat : lv4.toNat = lv3.toNat - 16 := by
                have hlv4_eq : lv4 = lv3 - BitVec.ofNat IntKind.u64.bits 16 := rfl
                rw [hlv4_eq]
                exact bv64_sub_small_toNat lv3 (by decide) h16_3
              rw [vcStmtListGen_cons_mk]
              change vcStmtGen true prog zlibPointerConfig _ _ _ _
                (adlerState m os nv3 sv3 lv4 (.ptr pb3 poff3) adv3) _
              refine vcStmtGen_of_checkDOAnn (fuel := 6) (avail := 16) rfl
                hro3_m hoff3 (Nat.le_refl _) (by omega) _ (fun adv3' sv3' => ?_)
              dsimp only [contPost_normal_mk]
              rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
              refine hro3_m.vcExprDiscard_addEq_var_u8
                (s := adlerState m os nv3 sv3' lv4 (.ptr pb3 poff3) adv3')
                (x := "buf") (mv := []) (pty := bytefPtrTy) (el := bytefElTy) (k := 16)
                rfl rfl rfl rfl (by decide) hoff3 (by omega) (by decide) ?_
              simp only [adlerState, symState_exitBlock_mk, List.length_cons, List.length_nil,
                Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil,
                RegEnv.set_cons, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
              simp only [regU64Nat, RegEnv.lookup_cons, beq_iff_eq, String.reduceEq, ↓reduceIte]
              exact ⟨by omega, nv3, sv3', lv4, pb3, _, pos3 + 16, hi3, adv3',
                rfl, rfl, hro3_m.int64_add_toInt (k := 16) hoff3 (by omega),
                by omega, roByteBuf_narrow hro3_m (by omega) (by omega)⟩
            · -- Loop 4: `while (len--) { adler += *buf++; sum2 += adler; }`
              rw [vcStmtListGen_cons_mk]
              refine vc_byteLoop
                (fun _ => ⟨pb3, poff3, pos3, hi3, rfl, hoff3, hlv3.symm ▸ hhi3, hro3_m⟩)
                (fun nv4 sv4 lv4 bufv4 adv4 => ?_)
              dsimp only [contPost_normal_mk]
              rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
              refine vc_mod_adler (fun adv5 => ?_)
              dsimp only [contPost_normal_mk]
              rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
              refine vc_mod_sum2 (fun sv5 => ?_)
              dsimp only [contPost_normal_mk, adlerState, kJoinOf, symState_exitBlock_mk,
                List.length_cons, List.length_nil, Nat.sub_self,
                List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
              exact ⟨nv4, sv5, lv4, bufv4, adv5, rfl⟩
          · subst hs'
            rw [vcStmtListGen_singleton_mk]
            exact vc_return_adler_sum2 hret_ok

noncomputable def adler32_z_frozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (ext : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig ext adler32TU_fn_adler32_z
      Adler32ZPre
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ Adler32Ret args rv) :=
  FrozenCallSpec.of_vcFn_ro (SpecEnv.empty prog zlibPointerConfig ext)
    adler32TU_fn_adler32_z adler32ZAnn Adler32ZPre Adler32Ret
    (prog_fns_adler32_z h.base) adler32ZAnn_erase
    (fun p hp => by simp [adler32TU_fn_adler32_z] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (fun hslot ⟨ad, buf, len, hargs, hptr, hr1, hrneq⟩ =>
      ⟨ad, buf, len, hargs, hptr,
        fun h1 => hslot.readable (hr1 h1),
        fun hne => (hrneq hne).imp id (fun h2 => h2.imp id hslot.readable)⟩)
    (adler32_z_vcFn h ext)

theorem adler32_z_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Adler32.adler32_z_contract :=
  (adler32_z_frozenSpec h ext).to_contractSafe_ro
    (prog_fns_adler32_z h.base) rfl ⟨rfl, rfl⟩ (prog_fnProtos_adler32_z h.base) rfl
    (fun p hp => by
      simp [adler32TU_fn_adler32_z] at hp
      rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ _ _ cv m' ⟨ad, buf, len, hargs, _⟩ ⟨bv, hret⟩ hcv => by
      subst hargs hret
      rw [show adler32TU_fn_adler32_z.retTy = uLongTy from rfl] at hcv
      dsimp only [CTy.isVoid, CTy.unqual] at hcv
      rw [castVal_uLong_self m' bv] at hcv
      injection hcv with hcv; subst hcv
      simp [Zlib.Adler32.adler32_z_contract])
    (fun m' _ _ ⟨bv, hret⟩ => by
      subst hret
      refine ⟨.int .u64 bv, ?_⟩
      rw [show adler32TU_fn_adler32_z.retTy = uLongTy from rfl]
      dsimp only [CTy.isVoid, CTy.unqual]
      exact castVal_uLong_self m' bv)
    (fun _ _ _ _ args _ hcp hawt => by
      obtain ⟨a0, buf, a2, hargs, ⟨ad, ha0⟩, hptr, ⟨len, ha2⟩⟩ := argsWellTyped_3 hawt
      subst hargs ha0 ha2
      exact ⟨ad, buf, len, rfl, hptr, hcp.1, hcp.2⟩)

/-! ## 5. `adler32` End-to-End `vcFn`, `FrozenCallSpec`, and `ContractSafe` -/

def Adler32Pre (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (adler : BV64) (buf : Val) (len : BV32),
    args = [.int .u64 adler, buf, .int .u32 len] ∧
    (buf = .null ∨ ∃ pb poff, buf = .ptr pb poff) ∧
    (len.toNat = 1 → Readable m buf 1) ∧
    (len.toNat ≠ 1 → buf = .null ∨ len.toNat = 0 ∨ Readable m buf len.toNat)

private def adler32Ann : AnnStmt :=
  annotateCStmt {} adler32TU_fn_adler32.body

private theorem adler32Ann_erase :
    adler32Ann.erase = adler32TU_fn_adler32.body :=
  erase_annotateCStmt {} adler32TU_fn_adler32.body

theorem adler32_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (ext : ExtHandler) :
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig ext) (adler32_z_frozenSpec h ext).spec)
      adler32TU_fn_adler32 adler32Ann
      Adler32Pre
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ Adler32Ret args rv) := by
  let fz := adler32_z_frozenSpec h ext
  have hctr :
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig ext) fz.spec).toContracts "adler32_z" =
        some fz.spec.toCallContract := by
    rw [SpecEnv.toContracts_apply, ← show fz.spec.sym = "adler32_z" from fz.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]
    rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨adler, buf, len, rfl, hbuf_ptr, hr1, hrneq⟩
  dsimp only [adler32TU_fn_adler32, adler32Ann,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  vc_zlib_env h
  dsimp only [fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk,
    vcStmtGen_returnStmt_some_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide)
    (prog_fnProtos_adler32_z h.base) ?_
  dsimp only [CTy.unqual]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨fz.sym_eq.symm, fz.retTy_eq.symm, by rw [fz.paramTys_eq], fz.variadic_eq.symm, ?_⟩
  have hb_not_undef : buf ≠ .undef := by
    rcases hbuf_ptr with rfl | ⟨_, _, rfl⟩ <;> intro hc <;> cases hc
  vc_steps
  refine ⟨hb_not_undef, ?_⟩
  vc_steps
  let len64 : BV64 := BitVec.ofInt IntKind.u64.bits (len.toNat : Int)
  have hlen64 : len64.toNat = len.toNat := by
    have hlt : len.toNat < 2 ^ 32 := len.isLt
    simp only [len64, BitVec.ofInt_natCast, BitVec.toNat_ofNat, IntKind.bits]
    exact Nat.mod_eq_of_lt (by omega)
  have hco : Sem.coerceCallArgs m fz.spec.paramTys fz.spec.variadic
      [(.int .u64 adler, .int .u64), (buf, bytefPtrTy), (.int .u32 len, .int .u32)] =
      some [.int .u64 adler, buf, .int .u64 len64] := by
    rw [fz.paramTys_eq, fz.variadic_eq]
    have hparams : adler32TU_fn_adler32_z.params.map (·.ty) = [uLongTy, bytefPtrTy, zSizeTy] := rfl
    have had_self : BitVec.ofInt IntKind.u64.bits (adler.toNat : Int) = adler := by simp
    rw [hparams, show adler32TU_fn_adler32_z.variadic = false from rfl]
    rcases hbuf_ptr with rfl | ⟨pb, poff, rfl⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal,
        CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, had_self, len64]
  rw [hco]
  dsimp only
  rw [fz.pre_eq]
  refine ⟨⟨adler, buf, len64, rfl, hbuf_ptr,
    fun h1 => hr1 (hlen64.symm.trans h1),
    fun hne => (hrneq (fun heq => hne (hlen64.trans heq))).imp id
      (fun h2 => (h2.imp (fun h0 => hlen64.trans h0) (fun hrd => hlen64 ▸ hrd)))⟩, ?_⟩
  intro rv m' os' hpo
  rw [fz.post_eq] at hpo
  rcases hpo with ⟨hmu, rfl, bv, rfl⟩
  vc_steps
  exact ⟨hmu, bv, rfl⟩

noncomputable def adler32_frozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (ext : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig ext adler32TU_fn_adler32
      Adler32Pre
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ Adler32Ret args rv) :=
  FrozenCallSpec.of_vcFn_ro
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig ext) (adler32_z_frozenSpec h ext).spec)
    adler32TU_fn_adler32 adler32Ann Adler32Pre Adler32Ret
    (prog_fns_adler32 h.base) adler32Ann_erase
    (fun p hp => by simp [adler32TU_fn_adler32] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (fun hslot ⟨ad, buf, len, hargs, hptr, hr1, hrneq⟩ =>
      ⟨ad, buf, len, hargs, hptr,
        fun h1 => hslot.readable (hr1 h1),
        fun hne => (hrneq hne).imp id (fun h2 => h2.imp id hslot.readable)⟩)
    (adler32_vcFn h ext)

theorem adler32_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Adler32.adler32_contract :=
  (adler32_frozenSpec h ext).to_contractSafe_ro
    (prog_fns_adler32 h.base) rfl ⟨rfl, rfl⟩ (prog_fnProtos_adler32 h.base) rfl
    (fun p hp => by
      simp [adler32TU_fn_adler32] at hp
      rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ _ _ cv m' ⟨ad, buf, len, hargs, _⟩ ⟨bv, hret⟩ hcv => by
      subst hargs hret
      rw [show adler32TU_fn_adler32.retTy = uLongTy from rfl] at hcv
      dsimp only [CTy.isVoid, CTy.unqual] at hcv
      rw [castVal_uLong_self m' bv] at hcv
      injection hcv with hcv; subst hcv
      simp [Zlib.Adler32.adler32_contract])
    (fun m' _ _ ⟨bv, hret⟩ => by
      subst hret
      refine ⟨.int .u64 bv, ?_⟩
      rw [show adler32TU_fn_adler32.retTy = uLongTy from rfl]
      dsimp only [CTy.isVoid, CTy.unqual]
      exact castVal_uLong_self m' bv)
    (fun _ _ _ _ args _ hcp hawt => by
      obtain ⟨a0, buf, a2, hargs, ⟨ad, ha0⟩, hptr, ⟨len, ha2⟩⟩ := argsWellTyped_3 hawt
      subst hargs ha0 ha2
      exact ⟨ad, buf, len, rfl, hptr, hcp.1, hcp.2⟩)

end Zlib.Proof.BenchMethod2
