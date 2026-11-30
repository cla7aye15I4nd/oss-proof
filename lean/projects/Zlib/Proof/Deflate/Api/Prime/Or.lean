import Zlib.Proof.Deflate.Api.Prime.Prime8

/-!
# `deflatePrime`: `s->bi_buf |= (ush)((value & ((1 << put) - 1)) << s->bi_valid);`
(`Zlib.Proof.DeflateApiPrimeOr`)

`primeOrSeg_holds` proves `PrimeOrSeg`. `BitStreamHeap.vc_orEq_bi_buf_u16` is the `ush`-typed
right-hand-side variant of `BitStreamHeap.vc_orEq_bi_buf`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

private theorem structAt_bs_set_bi_buf_pr {tags : TypeEnv} {m : Mem} {stBid pbufBid : BlockId}
    {pend : Nat} {biBuf biBuf' : BV16} {biValid : Nat}
    (hs : StructAt tags m stBid 0 internalStateSchema true
      (((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))).set
        "bi_buf" (.int .u16 biBuf'))) :
    StructAt tags m stBid 0 internalStateSchema true
      ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf')).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))) :=
  hs.congr_vals (fun f v _ hv => by
    dsimp only [FieldVals.set] at hv ⊢
    by_cases h1 : f.name = "bi_valid"
    · rw [h1] at hv ⊢; exact hv
    · simp only [beq_iff_eq, h1, ↓reduceIte] at hv ⊢
      by_cases h2 : f.name = "bi_buf"
      · rw [h2] at hv ⊢; exact hv
      · simp only [h2, ↓reduceIte] at hv ⊢; exact hv)

theorem BitStreamHeap.vc_orEq_bi_buf_u16
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String} {rhs : CExpr}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv rty s2 _ mh2 =>
      s2 = s ∧ mh2 = [] ∧ rty = .typedef "ush" (.int .u16) ∧ ∃ bv : BV16, rv = .int .u16 bv)
    (hk : ∀ (m' : Mem) (biBuf' : BV16),
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend biBuf' biValid
        ("bi_buf" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .orEq (.arrow (.var sVar) "bi_buf") rhs)) := by
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_buf (by decide) ?_
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s2 mv2 mh2 ⟨rfl, rfl, rfl, bv, rfl⟩
  refine sh.sAt.vc_compound_write_match rfl fd_bi_buf (by decide) (by vc_field_vals_tac)
    (fun _ hp => by cases hp) ?_
  bz_steps
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut' => ?_⟩
  exact hk m' _ (sh.step_stField fd_bi_buf (by simpa [bv_toInt_zero] using hmut')
    (structAt_bs_set_bi_buf_pr hs') sh.bvLe)

/-- Bit arithmetic of `value & ((1 << put) - 1)`: with `q = 2 ^ put ∈ [1, 2^16]` the masked value
is in `[0, q)`. -/
theorem prime_mask_bits (v : BitVec IntKind.i32.bits) (q : Int) (hq1 : 1 ≤ q) (hq : q ≤ 65536) :
    0 ≤ (v &&& (BitVec.ofInt IntKind.i32.bits q - BitVec.ofInt IntKind.i32.bits 1)).toInt ∧
    (v &&& (BitVec.ofInt IntKind.i32.bits q - BitVec.ofInt IntKind.i32.bits 1)).toInt < q := by
  have e32 : (2:Nat) ^ IntKind.i32.bits = 4294967296 := rfl
  have hm : (BitVec.ofInt IntKind.i32.bits q - BitVec.ofInt IntKind.i32.bits 1).toInt = q - 1 := by
    rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, e32,
      Int.bmod_eq_of_le (n := q) (m := 4294967296) (by omega) (by omega),
      Int.bmod_eq_of_le (n := 1) (m := 4294967296) (by omega) (by omega),
      Int.bmod_eq_of_le (n := q - 1) (m := 4294967296) (by omega) (by omega)]
  have hmn := bv32_toNat_of_toInt_nonneg (x := BitVec.ofInt IntKind.i32.bits q - BitVec.ofInt IntKind.i32.bits 1)
    (by rw [hm]; omega)
  rw [hm] at hmn
  have hx : (v &&& (BitVec.ofInt IntKind.i32.bits q - BitVec.ofInt IntKind.i32.bits 1)).toNat ≤
      (BitVec.ofInt IntKind.i32.bits q - BitVec.ofInt IntKind.i32.bits 1).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hc : 2 * (v &&& (BitVec.ofInt IntKind.i32.bits q - BitVec.ofInt IntKind.i32.bits 1)).toNat <
      2 ^ IntKind.i32.bits := by rw [e32]; omega
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [hc, ↓reduceIte]
  omega

set_option maxHeartbeats 12000000 in
theorem primeOrSeg_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : PrimeOrSeg h userExt := by
  intro k s mInit osInit stBid pbufBid pbsz pend biBuf bvn b v p needV strmPtr hregs sh hp0 hp16 hk
  have hok_d := internalStateLayoutOK_of_init h
  have hbvf : readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "bi_valid" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bvn : Int))) :=
    sh.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)
  rcases s with ⟨r, stk, mm, oo⟩
  dsimp only at hregs hbvf sh hk ⊢
  subst hregs
  dsimp only [prOrStmt, prBitsRest, annotateCStmtAux, prBodyC, prLoopC, prRestC, prBodyList,
    deflateTU_fn_deflatePrime, prCfg, annotateCStmtListAux]
  refine BitStreamHeap.vc_orEq_bi_buf_u16 sh rfl ?_ hk
  dsimp only [prRegsP]
  bz_steps
  try bz_rd
  bz_steps
  have h1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
  have hmin : IntKind.i32.minVal = -2147483648 := by decide
  have hmax : IntKind.i32.maxVal = 2147483647 := by decide
  have hnI : ((p.toInt.toNat : Nat) : Int) = p.toInt := Int.toNat_of_nonneg hp0
  have hn16 : p.toInt.toNat + bvn ≤ 16 := by omega
  have hQ1 : 1 ≤ 2 ^ p.toInt.toNat := Nat.one_le_two_pow
  have hQ16 : 2 ^ p.toInt.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
  have hQB : 2 ^ p.toInt.toNat * 2 ^ bvn ≤ 2 ^ 16 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hn16
  have hq : (2:Int) ^ p.toInt.toNat = ((2 ^ p.toInt.toNat : Nat) : Int) := by norm_cast
  have hQt : (BitVec.ofInt IntKind.i32.bits ((2 ^ p.toInt.toNat : Nat) : Int)).toInt = ((2 ^ p.toInt.toNat : Nat) : Int) := by
    rw [BitVec.toInt_ofInt, show (2:Nat) ^ IntKind.i32.bits = 4294967296 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [h1, Int.one_mul, hq, hQt]
  refine ⟨⟨hp0, by omega, by decide, decide_eq_true (by rw [hmin]; omega), decide_eq_true (by rw [hmax]; omega)⟩,
    ⟨decide_eq_true (by rw [hmin]; omega), decide_eq_true (by rw [hmax]; omega)⟩, ?_⟩
  have hmask := prime_mask_bits v ((2 ^ p.toInt.toNat : Nat) : Int) (by omega) (by omega)
  bz_rd
  bz_steps
  have hbt : (BitVec.ofInt IntKind.i32.bits (bvn : Int)).toInt = bvn := by
    rw [BitVec.toInt_ofInt, show (2:Nat) ^ IntKind.i32.bits = 4294967296 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [hbt, Int.toNat_natCast]
  have hq2 : (2:Int) ^ bvn = ((2 ^ bvn : Nat) : Int) := by norm_cast
  simp only [hq2]
  have hpos : (0:Int) < ((2 ^ bvn : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos bvn
  have hQB16 : 2 ^ p.toInt.toNat * 2 ^ bvn ≤ 65536 := hQB
  have hQB' : ((2 ^ p.toInt.toNat : Nat) : Int) * ((2 ^ bvn : Nat) : Int) ≤ 65536 := by
    have e : ((2 ^ p.toInt.toNat : Nat) : Int) * ((2 ^ bvn : Nat) : Int) =
        ((2 ^ p.toInt.toNat * 2 ^ bvn : Nat) : Int) := by norm_cast
    rw [e]; exact Int.ofNat_le.mpr hQB16
  have hXB : (v &&& (BitVec.ofInt IntKind.i32.bits ((2 ^ p.toInt.toNat : Nat) : Int) -
      BitVec.ofInt IntKind.i32.bits 1)).toInt * ((2 ^ bvn : Nat) : Int) < 65536 :=
    Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right hmask.2 hpos) hQB'
  have hX0 : 0 ≤ (v &&& (BitVec.ofInt IntKind.i32.bits ((2 ^ p.toInt.toNat : Nat) : Int) -
      BitVec.ofInt IntKind.i32.bits 1)).toInt * ((2 ^ bvn : Nat) : Int) :=
    Int.mul_nonneg hmask.1 (Int.le_of_lt hpos)
  exact ⟨⟨by omega, by omega, hmask.1, decide_eq_true (by rw [hmin]; omega),
    decide_eq_true (by rw [hmax]; omega)⟩, _, rfl⟩

/-- `ContractSafe` for `deflatePrime`, given segment (b) (`PrimeCopySeg`). -/
theorem deflatePrime_safe_of_copy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hcopy : ∃ annA : AnnStmt, annA.erase = prCopyC ∧ PrimeCopySeg h userExt annA) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract :=
  deflatePrime_safe_of_or h hcopy (primeOrSeg_holds h userExt)

end Zlib.Proof.DeflateApi
