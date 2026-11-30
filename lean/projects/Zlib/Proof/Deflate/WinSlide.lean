import Zlib.Proof.Deflate.StateInit

/-!
# Verified `FrozenCallSpec` for `slide_hash` (`Zlib.Proof.DeflateWinSlide`)

Proves `slideHashSpec` (`SlideHashPre'` / `FrozenSlideHashPost'`) using a single reusable
backward `u16` array-sliding `do-while` loop theorem (`vcStmt_u16_slide_doWhile`) shared by both
`s->head[0 .. hash_size)` and `s->prev[0 .. w_size)`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "vcp" : tactic =>
  `(tactic| (first | rfl | trivial | decide | exact Val.noConfusion | exact fun h => absurd h (by decide)))

/-! ## 1. `u16` Array-Slide Helpers (`slideU16`, `evalPtrAdd_u16_dec`, `vcReadDerefPlace_u16`) -/

def posCTy : CTy := .typedef "Pos" (.typedef "ush" (.int .u16))
def posfCTy : CTy := .typedef "Posf" posCTy
def uIntCTy : CTy := .typedef "uInt" (.int .u32)
def defStateCTy : CTy := .typedef "deflate_state" (.structTy "internal_state")

def slideU16 (wsize : Nat) (v : BitVec 16) : BitVec 16 :=
  if wsize ≤ v.toNat then BitVec.ofNat 16 (v.toNat - wsize) else 0#16

theorem evalPtrAdd_u16_dec {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {blk : Block} {el : CTy} {k : Nat}
    (hb : m.blocks b = some blk) (hk1 : 1 ≤ k) (hsz : 2 * k ≤ blk.size)
    (hel : el.unqual = .int .u16) :
    Sem.evalPtrAdd cfg tags m (.ptr b (Int64.ofNat (2 * k))) el (-1) =
      some (.ptr b (Int64.ofNat (2 * (k - 1)))) := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hsz_el : sizeofTy tags el = 2 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; rfl
  have hkz_f : ((-1 : Int) == 0 && cfg.allowAddZeroAny) = false := by cases cfg.allowAddZeroAny <;> rfl
  have hmax2 : max (1 : Int) (2 : Nat) = 2 := by decide
  have hoff := int64_ofNat_toInt_dw (n := 2 * k) (by omega)
  unfold Sem.evalPtrAdd
  simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb, hsz_el, hoff, hmax2,
    bind, Option.bind, guard, Pure.pure]
  have hg : (0 ≤ ((2 * k : Nat) : Int) + (-1) * 2 &&
      ((2 * k : Nat) : Int) + (-1) * 2 ≤ (blk.size : Int)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [hg]; simp only [↓reduceIte, Option.some.injEq]
  rw [show ((2 * k : Nat) : Int) + (-1) * 2 = ((2 * (k - 1) : Nat) : Int) by omega]
  exact congrArg (Val.ptr b) (congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 (2 * (k - 1))))

theorem readVal_u16_inv_dw {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {off : Int64} {rv : Val}
    (hb : m.blocks b = some blk) (hrv : Sem.readVal tags m b off (.int .u16) = some rv) :
    ∃ bs, m.readBytes b off 2 = some bs ∧ ∃ v, Mem.decodeInt .u16 bs = some v ∧ rv = .int .u16 v := by
  unfold Sem.readVal at hrv
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure, hb] at hrv
  cases hal : Mem.isAligned blk off IntKind.u16.align with
  | false => simp [hal, guard] at hrv
  | true =>
    simp only [hal, guard_true] at hrv
    have hbytes2 : IntKind.u16.bytes = 2 := rfl
    rw [hbytes2] at hrv
    cases hrb : m.readBytes b off 2 with
    | none => simp [hrb] at hrv
    | some bs =>
      simp only [hrb] at hrv
      cases hdec : Mem.decodeInt .u16 bs with
      | none => simp [hdec] at hrv
      | some bv => simp only [hdec, Option.some.injEq] at hrv; exact ⟨bs, rfl, bv, hdec, hrv.symm⟩

theorem decodeInt_u16_bytes_dw {x0 x1 : MemByte} {v : BitVec IntKind.u16.bits}
    (h : Mem.decodeInt .u16 [x0, x1] = some v) : (∃ u, x0 = .byte u) ∧ (∃ u, x1 = .byte u) := by
  cases x0 <;> cases x1 <;>
    simp_all [Mem.decodeInt, Mem.decodeInt.go, guard, bind, Option.bind, IntKind.bytes, IntKind.bits]

theorem nonPtrBytes_of_all_u16_some {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {len : Nat}
    (hb : m.blocks b = some blk) (hsz : 2 * len ≤ blk.size)
    (hhd : ∀ i < len, ∃ hv : BitVec 16,
      Sem.readVal tags m b (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv)) :
    NonPtrBytes m b (2 * len) := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  refine ⟨blk, hb, fun j hj => ?_⟩
  let i := j / 2
  have hi : i < len := by omega
  obtain ⟨hv, hrv⟩ := hhd i hi
  have hoff := int64_ofNat_toInt_dw (n := 2 * i) (by omega)
  have hnat : (Int64.ofNat (2 * i)).toInt.toNat = 2 * i := by rw [hoff, Int.toNat_natCast]
  have hin : Mem.inBounds blk (Int64.ofNat (2 * i)) 2 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
  have hrb := readBytes_of_bounds hb hin
  rw [hnat] at hrb
  change m.readBytes b (Int64.ofNat (2 * i)) 2 =
    some [blk.bytes (2 * i + 0), blk.bytes (2 * i + 1)] at hrb
  rw [Nat.add_zero] at hrb
  obtain ⟨bs, hrb', v', hdec, _⟩ := readVal_u16_inv_dw hb hrv
  rw [hrb] at hrb'; cases hrb'
  obtain ⟨h0_byte, h1_byte⟩ := decodeInt_u16_bytes_dw hdec
  rcases (by omega : j = 2 * i ∨ j = 2 * i + 1) with hj | hj
  · rw [hj]; exact Or.inr h0_byte
  · rw [hj]; exact Or.inr h1_byte

theorem MemMutRange.refl_dw {m : Mem} {b : BlockId} {lo hi : Nat} :
    MemMutRange m m b lo hi :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun blk hb => ⟨blk, hb, BlockMetaEq.refl blk, fun _ _ => rfl⟩⟩

theorem MemMutRange.trans_sub {m1 m2 m3 : Mem} {b : BlockId}
    {lo hi lo2 hi2 : Nat}
    (h12 : MemMutRange m1 m2 b lo hi)
    (h23 : MemMutRange m2 m3 b lo2 hi2)
    (hlo : lo ≤ lo2) (hhi : hi2 ≤ hi) :
    MemMutRange m1 m3 b lo hi := by
  refine ⟨Nat.le_trans h12.1 h23.1, fun x hx => (h23.2.1 x hx).trans (h12.2.1 x hx), fun blk1 hb1 => ?_⟩
  obtain ⟨blk2, hb2, hm12, hby12⟩ := h12.2.2 blk1 hb1
  obtain ⟨blk3, hb3, hm23, hby23⟩ := h23.2.2 blk2 hb2
  exact ⟨blk3, hb3, hm12.trans hm23, fun idx hout =>
    (hby23 idx (by omega)).trans (hby12 idx hout)⟩

theorem vcReadDerefPlace_u16_nonPtr {prog : Prog} {s : SymState} {mv : List String}
    {b : BlockId} {blk : Block} {k len : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hb : s.mem.blocks b = some blk)
    (heven : blk.baseAddr.toNat % 2 = 0)
    (hk : k < len) (hsz : 2 * len ≤ blk.size)
    (hnp : NonPtrBytes s.mem b (2 * len))
    (hk_cont : ∀ v : BitVec 16,
      (∀ pv : BitVec 16,
        Sem.readVal prog.tags s.mem b (Int64.ofNat (2 * k)) (.int .u16) = some (.int .u16 pv) → v = pv) →
      K (.int .u16 v) (.int .u16) s mv []) :
    vcReadDerefPlace prog zlibPointerConfig s mv [] b (Int64.ofNat (2 * k)) posfCTy K := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hrv_eq : Sem.readVal prog.tags s.mem b (Int64.ofNat (2 * k)) posfCTy =
      Sem.readVal prog.tags s.mem b (Int64.ofNat (2 * k)) (.int .u16) := by
    simp [Sem.readVal, posfCTy, posCTy, CTy.unqual]
  unfold vcReadDerefPlace
  dsimp only [posfCTy, posCTy, CTy.unqual, CTy.decay, CTy.intKind?, isNonAggRvalTy,
    zlibPointerConfig, IntKind.signed, IntKind.align, IntKind.bytes, IntKind.bits]
  refine ⟨rfl, ⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [posfCTy, posCTy] at hrv_eq
  rw [hrv_eq]
  cases hrv : Sem.readVal prog.tags s.mem b (Int64.ofNat (2 * k)) (.int .u16) with
  | some rv =>
    have hrv_inv : ∃ v0 : BitVec 16, rv = .int .u16 v0 := by
      obtain ⟨_, _, v0, _, e⟩ := readVal_u16_inv_dw hb hrv; exact ⟨v0, e⟩
    obtain ⟨v0, rfl⟩ := hrv_inv
    exact hk_cont v0 (fun pv hpv => by
      rw [hrv] at hpv; exact eq_of_heq (Val.int.inj (Option.some.inj hpv)).2)
  | none =>
    have hoff := int64_ofNat_toInt_dw (n := 2 * k) (by omega)
    have hnat : (Int64.ofNat (2 * k)).toInt.toNat = 2 * k := by rw [hoff, Int.toNat_natCast]
    have hal := isAligned_u16_of_baseEven (k := k) heven (by omega)
    have hin : Mem.inBounds blk (Int64.ofNat (2 * k)) 2 = true :=
      inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
    have hrb := readBytes_of_bounds hb hin
    rw [hnat] at hrb
    change s.mem.readBytes b (Int64.ofNat (2 * k)) 2 =
      some [blk.bytes (2 * k + 0), blk.bytes (2 * k + 1)] at hrb
    rw [Nat.add_zero] at hrb
    rcases hnp with ⟨blk_np, hb_np, hbytes_np⟩
    rw [hb] at hb_np; cases hb_np
    have hall : ([blk.bytes (2 * k), blk.bytes (2 * k + 1)]).all
        (fun mb => match mb with | .byte _ | .undef => true | _ => false) = true := by
      rcases hbytes_np (2 * k) (by omega) with h0 | ⟨u0, h0⟩ <;>
        rcases hbytes_np (2 * k + 1) (by omega) with h1 | ⟨u1, h1⟩ <;>
        simp [h0, h1]
    exact ⟨rfl, ⟨blk, hb, hal, _, hrb, hall⟩,
      fun v => hk_cont v (fun _ hpv => by rw [hrv] at hpv; cases hpv)⟩

/-! ## 2. Loop Annotation & Reusable Backward `u16` Slide Theorem -/

def slideLoopMeas (s : SymState) : Nat :=
  match s.regs.lookup "n" with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

def slideLoopInv (prog : Prog) (s0 : SymState) (k : Nat) (s1 : SymState) : Prop :=
  ∃ (arrBid stBid : BlockId) (len wsize : Nat) (blk0 : Block) (mInitVal mVal : Val),
    1 ≤ len ∧ len ≤ 65536 ∧ 512 ≤ wsize ∧ wsize ≤ 32768 ∧
    1 ≤ k ∧ k ≤ len ∧
    s0.mem.blocks arrBid = some blk0 ∧ blk0.perm = .rw ∧
    2 * len ≤ blk0.size ∧ blk0.baseAddr.toNat % 2 = 0 ∧
    NonPtrBytes s0.mem arrBid (2 * len) ∧
    s0.regs = [("wsize", .int .u32 (BitVec.ofNat IntKind.u32.bits wsize), uIntCTy),
               ("p", .ptr arrBid (Int64.ofNat (2 * len)), .ptr posfCTy),
               ("m", mInitVal, .int .u32),
               ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits len), .int .u32),
               ("s", .ptr stBid 0, .ptr defStateCTy)] ∧
    s0.stack = [] ∧
    s1.regs = [("wsize", .int .u32 (BitVec.ofNat IntKind.u32.bits wsize), uIntCTy),
               ("p", .ptr arrBid (Int64.ofNat (2 * k)), .ptr posfCTy),
               ("m", mVal, .int .u32),
               ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits k), .int .u32),
               ("s", .ptr stBid 0, .ptr defStateCTy)] ∧
    s1.stack = [] ∧ s1.os = s0.os ∧
    MemMutRange s0.mem s1.mem arrBid 0 (2 * len) ∧
    NonPtrBytes s1.mem arrBid (2 * len) ∧
    (∀ j < k,
      Sem.readVal prog.tags s1.mem arrBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal prog.tags s0.mem arrBid (Int64.ofNat (2 * j)) (.int .u16)) ∧
    (∀ j, k ≤ j → j < len →
      (∃ v' : BitVec 16,
        Sem.readVal prog.tags s1.mem arrBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v')) ∧
      (∀ v : BitVec 16,
        Sem.readVal prog.tags s0.mem arrBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v) →
        Sem.readVal prog.tags s1.mem arrBid (Int64.ofNat (2 * j)) (.int .u16) =
          some (.int .u16 (slideU16 wsize v))))

private def slideHashAnnCfg (prog : Prog) : AnnConfig where
  loops := fun
    | 0 | 1 => some { inv := slideLoopInv prog, meas := slideLoopMeas }
    | _ => none

private def slideHashAnn (prog : Prog) : AnnStmt :=
  annotateCStmt (slideHashAnnCfg prog) deflateTU_fn_slide_hash.body

private theorem slideHashAnn_erase (prog : Prog) :
    (slideHashAnn prog).erase = deflateTU_fn_slide_hash.body :=
  erase_annotateCStmt (slideHashAnnCfg prog) deflateTU_fn_slide_hash.body

private def slideLoopBodyAnn : AnnStmt :=
  match deflateTU_fn_slide_hash.body with
  | .block (_ :: _ :: _ :: _ :: _ :: .doWhileStmt body _ :: _) =>
    (annotateCStmtAux {} 0 0 body).1
  | _ => .nop

private def slideLoopCondExpr : CExpr :=
  match deflateTU_fn_slide_hash.body with
  | .block (_ :: _ :: _ :: _ :: _ :: .doWhileStmt _ cond :: _) => cond
  | _ => .lit 0 .i32 .none .dec none

/-- Evaluate `(Pos)(m >= wsize ? m - wsize : NIL)` to `.int .u16 (slideU16 wsize v)`. -/
private theorem vcExprR_slide_rhs {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {arrBid stBid : BlockId} {k wsize : Nat} {v : BitVec 16} {sym : Option String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hw_hi : wsize ≤ 32768)
    (hregs : s.regs = [("wsize", .int .u32 (BitVec.ofNat IntKind.u32.bits wsize), uIntCTy),
                       ("p", .ptr arrBid (Int64.ofNat (2 * (k - 1))), .ptr posfCTy),
                       ("m", .int .u32 (BitVec.ofNat IntKind.u32.bits v.toNat), .int .u32),
                       ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits k), .int .u32),
                       ("s", .ptr stBid 0, .ptr defStateCTy)])
    (hk : K (.int .u16 (slideU16 wsize v)) posCTy s [] []) :
    vcExprR prog zlibPointerConfig contracts baseEnv s [] []
      (.cast posCTy (.paren (.cond (.binary .ge (.var "m") (.var "wsize"))
        (.binary .sub (.var "m") (.var "wsize"))
        (.lit 0 .i32 .none .dec sym)))) K := by
  have hv_lt32 : v.toNat < 2 ^ 32 := Nat.lt_trans v.isLt (by decide)
  have hw_lt32 : wsize < 2 ^ 32 := by omega
  have hm_nat : (BitVec.ofNat IntKind.u32.bits v.toNat).toNat = v.toNat := by
    simp [IntKind.bits, Nat.mod_eq_of_lt hv_lt32]
  have hw_nat : (BitVec.ofNat IntKind.u32.bits wsize).toNat = wsize := by
    simp [IntKind.bits, Nat.mod_eq_of_lt hw_lt32]
  obtain ⟨regs, stk, mem, os⟩ := s
  dsimp only at hregs; subst hregs
  rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk]
  unfold vcExprR
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy, uIntCTy, CTy.unqual, CTy.decay]
  unfold vcExprR
  simp only [RegEnv.lookup_cons, 
    beq_self_eq_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have hvn_u32 : ∀ bv, valIntNum .u32 bv = (bv.toNat : Int) := fun _ => rfl
  have hm_id : BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u32.bits v.toNat).toNat : Int) =
      BitVec.ofNat IntKind.u32.bits v.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw_id : BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u32.bits wsize).toNat : Int) =
      BitVec.ofNat IntKind.u32.bits wsize := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [hvn_u32, hm_nat, hw_nat]
  refine ⟨trivial, by decide, Val.noConfusion, trivial, by decide, Val.noConfusion, trivial, ?_⟩
  have hv_ofInt : (BitVec.ofInt IntKind.u32.bits (v.toNat : Int)).toNat = v.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv_lt32
  have hw_ofInt : (BitVec.ofInt IntKind.u32.bits (wsize : Int)).toNat = wsize := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw_lt32
  by_cases hge : wsize ≤ v.toNat
  · have hcmp : Sem.cmpOrd .ge (v.toNat : Int) (wsize : Int) = true := by
      unfold Sem.cmpOrd; exact decide_eq_true (by omega)
    simp only [hv_ofInt, hw_ofInt, hcmp, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    unfold vcExprR
    try simp only []
    unfold vcExprR
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay]
    unfold vcExprR
    simp only [RegEnv.lookup_cons, 
      beq_self_eq_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual]
    rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
    simp only [hvn_u32, hm_id, hw_id]
    refine ⟨by decide, by first | decide | trivial | exact Val.noConfusion,
      by first | exact Val.noConfusion | trivial, by first | decide | trivial | exact Val.noConfusion,
      by first | decide | trivial | exact Val.noConfusion, by first | exact Val.noConfusion | trivial, ?_⟩
    refine ⟨by first | exact trivial | exact fun h => absurd h (by decide), ?_⟩
    have hsub16 : vcPureCast? posCTy
        (.int .u32 (BitVec.ofNat IntKind.u32.bits v.toNat - BitVec.ofNat IntKind.u32.bits wsize)) =
        some (.int .u16 (slideU16 wsize v)) := by
      simp only [vcPureCast?, posCTy, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
        IntKind.signed, IntKind.bits, valIntNum, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      unfold slideU16; simp only [hge, ↓reduceIte]
      refine congrArg (Val.int IntKind.u16) ?_
      apply BitVec.eq_of_toNat_eq
      have hlt16 : v.toNat - wsize < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.isLt
      simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt16]
      show ((BitVec.ofNat 32 v.toNat - BitVec.ofNat 32 wsize : BitVec 32)).toNat % 2 ^ 16 = v.toNat - wsize
      have hv16 := v.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt32,
        Nat.mod_eq_of_lt hw_lt32]
      omega
    exact vcCast_of_pure hsub16 hk
  · have hcmp : Sem.cmpOrd .ge (v.toNat : Int) (wsize : Int) = false := by
      unfold Sem.cmpOrd; exact decide_eq_false (by omega)
    simp only [hv_ofInt, hw_ofInt, hcmp, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    unfold vcExprR
    have hz16 : vcPureCast? posCTy (.int .i32 (BitVec.ofInt 32 0)) =
        some (.int .u16 (slideU16 wsize v)) := by
      unfold slideU16
      simp [vcPureCast?, posCTy, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
        IntKind.signed, IntKind.bits, valIntNum, hge]
    exact vcCast_of_pure hz16 hk

private theorem u32_dec_aux (n : Nat) (h1 : 1 ≤ n) :
    BitVec.ofInt 32 ((BitVec.ofNat 32 n).toNat : Int) + BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt =
      BitVec.ofNat 32 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [BitVec.ofInt_toInt, BitVec.ofInt_neg, BitVec.ofInt_ofNat, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel, ← BitVec.sub_eq_add_neg,
    BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

/-- Reusable VC theorem for the backward `u16` slide `do-while` loop in `slide_hash`. -/
theorem vcStmt_u16_slide_doWhile {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {mBase : Mem} {os : OSState}
    {arrBid stBid : BlockId} {len wsize : Nat} {blk0 : Block} {mInitVal : Val}
    (hlen_lo : 1 ≤ len) (hlen_hi : len ≤ 65536)
    (hw_lo : 512 ≤ wsize) (hw_hi : wsize ≤ 32768)
    (hb0 : mBase.blocks arrBid = some blk0)
    (hrw0 : blk0.perm = .rw)
    (hsz0 : 2 * len ≤ blk0.size)
    (heven0 : blk0.baseAddr.toNat % 2 = 0)
    (hnp0 : NonPtrBytes mBase arrBid (2 * len))
    (hpost : ∀ mOut mEndVal,
      MemMutRange mBase mOut arrBid 0 (2 * len) →
      NonPtrBytes mOut arrBid (2 * len) →
      (∀ j < len,
        (∃ v' : BitVec 16,
          Sem.readVal prog.tags mOut arrBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v')) ∧
        (∀ v : BitVec 16,
          Sem.readVal prog.tags mBase arrBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v) →
          Sem.readVal prog.tags mOut arrBid (Int64.ofNat (2 * j)) (.int .u16) =
            some (.int .u16 (slideU16 wsize v)))) →
      k.normal
        { regs := [("wsize", .int .u32 (BitVec.ofNat IntKind.u32.bits wsize), uIntCTy),
                   ("p", .ptr arrBid 0, .ptr posfCTy),
                   ("m", mEndVal, .int .u32),
                   ("n", .int .u32 0, .int .u32),
                   ("s", .ptr stBid 0, .ptr defStateCTy)],
          stack := [], mem := mOut, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy k
      { regs := [("wsize", .int .u32 (BitVec.ofNat IntKind.u32.bits wsize), uIntCTy),
                 ("p", .ptr arrBid (Int64.ofNat (2 * len)), .ptr posfCTy),
                 ("m", mInitVal, .int .u32),
                 ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits len), .int .u32),
                 ("s", .ptr stBid 0, .ptr defStateCTy)],
        stack := [], mem := mBase, os := os }
      (.doWhileLoop slideLoopBodyAnn slideLoopCondExpr (slideLoopInv prog) slideLoopMeas) := by
  have hlen32 : (BitVec.ofNat IntKind.u32.bits len).toNat = len := by
    simp [IntKind.bits, Nat.mod_eq_of_lt (by omega : len < 2 ^ 32)]
  rw [vcStmtGen_doWhileLoop_mk]
  simp only [↓reduceIte]
  refine ⟨?_, fun n_iter s1 hinv => ?_⟩
  · -- Loop entry invariant at `k = slideLoopMeas s0 = len`
    have hmeas0 : slideLoopMeas
        { regs := [("wsize", .int .u32 (BitVec.ofNat IntKind.u32.bits wsize), uIntCTy),
                   ("p", .ptr arrBid (Int64.ofNat (2 * len)), .ptr posfCTy), ("m", mInitVal, .int .u32),
                   ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits len), .int .u32), ("s", .ptr stBid 0, .ptr defStateCTy)],
          stack := [], mem := mBase, os := os } = len := by simp [slideLoopMeas, hlen32]
    rw [hmeas0]
    exact ⟨arrBid, stBid, len, wsize, blk0, mInitVal, mInitVal, hlen_lo, hlen_hi, hw_lo, hw_hi, hlen_lo, Nat.le_refl _,
      hb0, hrw0, hsz0, heven0, hnp0, rfl, rfl, rfl, rfl, rfl,
      MemMutRange.refl_dw, hnp0, fun _ _ => rfl, fun _ hge hlt => absurd hlt (Nat.not_lt_of_ge hge)⟩
  · -- Inductive loop body + `--n` condition
    rcases hinv with ⟨arrBid1, stBid1, len1, wsize1, blk01, mInit1, mVal,
      _, _, _, _, hk1, hk_le, _, _, _, _, _, hs0_regs, _, hs1_regs, hs1_stk, hs1_os, hmut1, hnp1, hpre_eq, hpost_slid⟩
    dsimp only at hs0_regs hs1_os
    have heq_w : BitVec.ofNat IntKind.u32.bits wsize = BitVec.ofNat IntKind.u32.bits wsize1 := by
      injection hs0_regs with e1 _; injection e1 with _ e2; injection e2 with e3 _; exact eq_of_heq (Val.int.inj e3).2
    have hw1_eq : wsize1 = wsize := by have := congrArg BitVec.toNat heq_w; simp only [IntKind.bits, BitVec.toNat_ofNat] at this; omega
    have harr_eq : arrBid1 = arrBid := by
      injection hs0_regs with _ t1; injection t1 with e1 _; injection e1 with _ e2; injection e2 with e3 _; exact (Val.ptr.inj e3).1.symm
    have hlen_bv : BitVec.ofNat IntKind.u32.bits len = BitVec.ofNat IntKind.u32.bits len1 := by
      injection hs0_regs with _ t1; injection t1 with _ t2; injection t2 with _ t3
      injection t3 with e1 _; injection e1 with _ e2; injection e2 with e3 _; exact eq_of_heq (Val.int.inj e3).2
    have hlen1_eq : len1 = len := by have := congrArg BitVec.toNat hlen_bv; simp only [IntKind.bits, BitVec.toNat_ofNat] at this; omega
    have hst_eq : stBid1 = stBid := by
      injection hs0_regs with _ t1; injection t1 with _ t2; injection t2 with _ t3
      injection t3 with _ t4; injection t4 with e1 _; injection e1 with _ e2; injection e2 with e3 _; exact (Val.ptr.inj e3).1.symm
    subst wsize1 arrBid1 len1 stBid1
    cases s1 with | mk regs1 stk1 mem1 os1 =>
    dsimp only at hs1_regs hs1_stk hs1_os hmut1 hnp1 hpre_eq hpost_slid
    subst hs1_regs hs1_stk hs1_os
    obtain ⟨blk1, hb1, hmeta1, _⟩ := hmut1.2.2 blk0 hb0
    have hrw1 : blk1.perm = .rw := hmeta1.2.2.1.trans hrw0
    have hsz1 : 2 * len ≤ blk1.size := hmeta1.1 ▸ hsz0
    have heven1 : blk1.baseAddr.toNat % 2 = 0 := hmeta1.2.2.2.2 ▸ heven0
    have hdec_p := evalPtrAdd_u16_dec (cfg := zlibPointerConfig) (tags := prog.tags)
      (el := posfCTy) hb1 hk1 (by omega) rfl
    dsimp only [slideLoopBodyAnn, slideLoopCondExpr, deflateTU_fn_slide_hash,
      annotateCStmtAux, annotateCStmtListAux]
    -- Statement 1: `m = *--p;`
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    unfold vcExprDiscard
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    unfold vcExprR
    unfold vcExprR
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [posfCTy, posCTy, CTy.isConst, CTy.isPtr, CTy.unqual]
    refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
    unfold vcBinary Sem.applyBinary
    dsimp only [posfCTy, posCTy, CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?,
      IntKind.signed, IntKind.bits, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_false, Bool.false_or, Bool.true_and, Bool.and_false,
      show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [posfCTy, posCTy] at hdec_p
    rw [show (BitVec.ofInt 32 (-1)).toInt = -1 from rfl, hdec_p]
    dsimp only [Option.map]
    refine vcCast_of_pure (rv := .ptr arrBid (Int64.ofNat (2 * (n_iter - 1)))) ?_ ?_
    · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    refine ⟨Or.inr ⟨_, _, rfl⟩, fun off_p hoff_p => ?_⟩
    subst hoff_p
    simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    refine vcReadDerefPlace_u16_nonPtr hb1 heven1 (by omega : n_iter - 1 < len) hsz1 hnp1
      (fun v hv_eq => ?_)
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    try dsimp only [CTy.isConst]
    refine ⟨by decide, trivial, trivial, ?_⟩
    refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat IntKind.u32.bits v.toNat)) ?_ ?_
    · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_natCast]
    refine ⟨⟨_, rfl⟩, fun bv_m hbv_m => ?_⟩
    subst hbv_m
    simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    -- Statement 2: `*p = (Pos)(m >= wsize ? m - wsize : NIL);`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    unfold vcExprDiscard vcExprL vcExprR
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [isScalarPlaceTy, posfCTy, posCTy, CTy.unqual, CTy.decay, isAggTy]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine vcExprR_slide_rhs (arrBid := arrBid) (stBid := stBid) (k := n_iter) (v := v) hw_hi ?_ ?_
    · rfl
    obtain ⟨mem2, blk2, hwv2, hb2, hwa2, hmut_step, hrd_same2, hrd_oth2⟩ :=
      writeVal_u16_even_spec (tags := prog.tags) (ty := posfCTy)
        (k := n_iter - 1) (val := slideU16 wsize v) hb1 hrw1 heven1 (by omega) rfl rfl
    unfold vcAssignPlaceFinish
    dsimp only [Sem.assignOpToBin?, posfCTy, posCTy, isAggTy, CTy.unqual]
    refine ⟨⟨blk1, hb1⟩, (fun _ hp => by cases hp), ?_⟩
    refine vcCast_of_pure (rv := .int .u16 (slideU16 wsize v)) ?_ ?_
    · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    dsimp only [posfCTy, posCTy] at hwv2
    rw [hwv2]
    refine ⟨⟨_, rfl⟩, ?_⟩
    dsimp only [SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take,
      List.map, freeStack_nil, contPost_normal_mk]
    -- Condition `while (--n)`:
    have hmut2 : MemMutRange mBase mem2 arrBid 0 (2 * len) :=
      MemMutRange.trans_sub hmut1 hmut_step (by omega) (by omega)
    have hnp2 : NonPtrBytes mem2 arrBid (2 * len) := by
      obtain ⟨blkn, hbn, hbyn⟩ := hnp1
      rw [hb1] at hbn; cases hbn
      exact nonPtrBytes_of_blockWrittenAt_bytes (bs := [UInt8.ofNat ((slideU16 wsize v).toNat % 256),
        UInt8.ofNat (((slideU16 wsize v).toNat >>> 8) % 256)])
        hb2 hbyn hwa2
    have hpost2 : ∀ j, n_iter - 1 ≤ j → j < len →
        (∃ v' : BitVec 16,
          Sem.readVal prog.tags mem2 arrBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v')) ∧
        (∀ v0 : BitVec 16,
          Sem.readVal prog.tags mBase arrBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v0) →
          Sem.readVal prog.tags mem2 arrBid (Int64.ofNat (2 * j)) (.int .u16) =
            some (.int .u16 (slideU16 wsize v0))) := by
      intro j hj_lo hj_hi
      by_cases heq_j : j = n_iter - 1
      · subst heq_j
        refine ⟨⟨slideU16 wsize v, hrd_same2⟩, fun v0 hv0 => ?_⟩
        have hv0_m1 : Sem.readVal prog.tags mem1 arrBid (Int64.ofNat (2 * (n_iter - 1))) (.int .u16) =
            some (.int .u16 v0) := (hpre_eq (n_iter - 1) (by omega)).trans hv0
        rw [← hv_eq v0 hv0_m1]; exact hrd_same2
      · have hgt_j : n_iter ≤ j := by omega
        have hoth := hrd_oth2 j heq_j (by omega)
        obtain ⟨⟨v', hrv'⟩, hsl'⟩ := hpost_slid j hgt_j hj_hi
        exact ⟨⟨v', hoth.trans hrv'⟩, fun v0 hv0 => hoth.trans (hsl' v0 hv0)⟩
    unfold vcExprR
    try simp only []
    try dsimp only [CTy.isConst]
    refine ⟨by vcp, by vcp, by vcp, ?_⟩
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.u32.usualArith .i32 = .u32 from rfl,
        show ∀ bv, valIntNum .u32 bv = (bv.toNat : Int) from fun _ => rfl,
        show ∀ bv, valIntNum .i32 bv = bv.toInt from fun _ => rfl]
    refine ⟨fun h => absurd h (by decide), ?_⟩
    have hbv : BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u32.bits n_iter).toNat : Int) +
        BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
        BitVec.ofNat IntKind.u32.bits (n_iter - 1) := u32_dec_aux n_iter hk1
    have hbv' : BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 n_iter)) +
        BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
        BitVec.ofNat IntKind.u32.bits (n_iter - 1) := hbv
    have hdec_n : vcPureCast? (.int .u32)
        (.int .u32 (BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u32.bits n_iter).toNat : Int) +
          BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt)) =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits (n_iter - 1))) := by
      rw [hbv]
      have hn1_mod : ((n_iter - 1 : Nat) : Int) % 4294967296 = ((n_iter - 1 : Nat) : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      simp [vcPureCast?, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
        IntKind.bits, valIntNum, hn1_mod, BitVec.ofInt_natCast]
    refine vcCast_of_pure hdec_n ?_
    refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
    subst hnv
    simp only [Nat.zero_add, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil,
      RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [vcBranch_int]
    have hn1_toNat : (BitVec.ofNat IntKind.u32.bits (n_iter - 1)).toNat = n_iter - 1 := by
      simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n_iter - 1 < 4294967296)]
    refine ⟨fun hne0 => ?_, fun heq0 => ?_⟩
    · have hne0' : BitVec.ofNat IntKind.u32.bits (n_iter - 1) ≠ 0 := by
        rw [← hbv']; exact hne0
      have hk2 : 1 ≤ n_iter - 1 := by
        refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hc => hne0' ?_)
        rw [hc]; try rfl
      have hmeas_next : slideLoopMeas
          { regs := [("wsize", .int .u32 (BitVec.ofNat 32 wsize), uIntCTy),
                     ("p", .ptr arrBid (Int64.ofNat (2 * (n_iter - 1))),
                       .ptr (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16))))),
                     ("m", .int .u32 (BitVec.ofNat IntKind.u32.bits v.toNat), .int .u32),
                     ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits (n_iter - 1)), .int .u32),
                     ("s", .ptr stBid 0, .ptr defStateCTy)],
            stack := [], mem := mem2, os := os1 } = n_iter - 1 := by
        simp [slideLoopMeas, hn1_toNat]
      first | rw [hmeas_next] | erw [hmeas_next]
      refine ⟨by omega, arrBid, stBid, len, wsize, blk0, mInitVal,
        .int .u32 (BitVec.ofNat IntKind.u32.bits v.toNat),
        hlen_lo, hlen_hi, hw_lo, hw_hi, hk2, by omega,
        hb0, hrw0, hsz0, heven0, hnp0, rfl, rfl, rfl, rfl, rfl,
        hmut2, hnp2, fun j hj => ?_, hpost2⟩
      exact (hrd_oth2 j (by omega) (by omega)).trans (hpre_eq j (by omega))
    · have hk_eq1 : n_iter = 1 := by
        have hz : BitVec.ofNat IntKind.u32.bits (n_iter - 1) = 0 := by
          rw [← hbv']; exact Classical.not_not.mp heq0
        have := congrArg BitVec.toNat hz
        rw [hn1_toNat] at this; simp at this; omega
      subst hk_eq1
      exact hpost mem2 (.int .u32 (BitVec.ofNat IntKind.u32.bits v.toNat)) hmut2 hnp2
        (fun j hj => hpost2 j (Nat.zero_le j) hj)

/-! ## 3. `slide_hash` Whole-Function VC & Framing Lemmas -/

private theorem slideHash_assemble_post {prog : Prog} {gEnv : Env} {m0 m m1 m2 m3 : Mem}
    {os0 os : OSState} {dw : DeflateWitness} {wsize hsize : Nat}
    {hblk0 pblk0 : Block} {fv0 fv3 : FieldVals}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hne_sp : dw.stBid ≠ dw.prevBid) (hne_sh : dw.stBid ≠ dw.headBid) (hne_ph : dw.prevBid ≠ dw.headBid)
    (hst_rw : HeapRwBlock m dw.stBid 5968 8)
    (hpb0 : m.blocks dw.prevBid = some pblk0) (hpk0 : pblk0.kind = .heap) (hpp0 : pblk0.perm = .rw)
    (hhb0 : m.blocks dw.headBid = some hblk0) (hhk0 : hblk0.kind = .heap) (hhp0 : hblk0.perm = .rw)
    (r_ws : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (r_hs : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (r_pv : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "prev" = some (.ptr dw.prevBid 0))
    (r_hd : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "head" = some (.ptr dw.headBid 0))
    (hs0 : StructAt prog.tags m dw.stBid 0 internalStateSchema true fv0)
    (hmut_hd : MemMutRange m m1 dw.headBid 0 (2 * hsize))
    (hm1_pv : m1.blocks dw.prevBid = some pblk0)
    (hmut_pv : MemMutRange m1 m2 dw.prevBid 0 (2 * wsize))
    (hnp_pv2 : NonPtrBytes m2 dw.prevBid (2 * wsize))
    (hm2_st : m2.blocks dw.stBid = m.blocks dw.stBid)
    (hm2_hd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (shb2 : SymHeap1B prog.tags m2 os m3 os dw.stBid 0 internalStateSchema fv3 ["slid"])
    (hslid_fv : fv3 "slid" = some (.int .i32 1))
    (hhd_slid : ∀ j < hsize,
      (∃ v' : BitVec 16, Sem.readVal prog.tags m1 dw.headBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v')) ∧
      (∀ v : BitVec 16, Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v) →
        Sem.readVal prog.tags m1 dw.headBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 (slideU16 wsize v))))
    (hpv_slid : ∀ j < wsize,
      (∃ v' : BitVec 16, Sem.readVal prog.tags m2 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v')) ∧
      (∀ v : BitVec 16, Sem.readVal prog.tags m1 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v) →
        Sem.readVal prog.tags m2 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 (slideU16 wsize v)))) :
    FrozenSlideHashPost' prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void m3 os := by
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp_d := internalStateSchemaComplete_of_init h
  have hm3_pv : m3.blocks dw.prevBid = m2.blocks dw.prevBid :=
    shb2.sh.eff_block.2.2.1 dw.prevBid (by obtain ⟨_, hb, _⟩ := hnp_pv2; simp [hb])
      (touchesBlock_nil _) hne_sp.symm id
  have hm3_hd : m3.blocks dw.headBid = m1.blocks dw.headBid := by
    obtain ⟨hblk1, hhb1, _⟩ := hmut_hd.2.2 hblk0 hhb0
    exact (shb2.sh.eff_block.2.2.1 dw.headBid (by simp [hm2_hd, hhb1])
      (touchesBlock_nil _) hne_sh.symm id).trans hm2_hd
  have heff_hd : LocalEffect m m1 os os [] (fun b => b = dw.headBid) (fun _ => False) (fun _ => False) :=
    (LocalEffect.of_memMutRange (os := os) hmut_hd (by simp [hhb0])).range_to_block1
  have heff_pv : LocalEffect m1 m2 os os [] (fun b => b = dw.prevBid) (fun _ => False) (fun _ => False) :=
    (LocalEffect.of_memMutRange (os := os) hmut_pv (by simp [hm1_pv])).range_to_block1
  have heff_12 : LocalEffect m m2 os os []
      (fun b => b = dw.stBid ∨ b = dw.prevBid ∨ b = dw.headBid) (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_blocks_noAlloc heff_hd heff_pv (fun _ h => Or.inr (Or.inr h)) (fun _ h => Or.inr (Or.inl h))
  have heff_all : LocalEffect m m3 os os []
      (fun b => b = dw.stBid ∨ b = dw.prevBid ∨ b = dw.headBid) (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_blocks_noAlloc heff_12 shb2.sh.eff_block (fun _ h => h) (fun _ h => Or.inl h)
  have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os := by
    refine LocalEffect.to_libGlobalsOk hlib heff_all (fun x hm0x hne => ⟨touchesBlock_nil x, ?_, id⟩)
    rintro (rfl | rfl | rfl)
    · obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := hlib.2.1.1 _ blk0 hblk0_g hne
      have hm_g := (hlib.2.2.roGlobals _ hm0x hne).trans hblk0_g
      rcases hst_rw with ⟨stblk, hstb, _, hstp, _⟩
      rw [hm_g] at hstb; cases hstb; rw [hstp] at hro; cases hro.1
    · obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := hlib.2.1.1 _ blk0 hblk0_g hne
      have hm_g := (hlib.2.2.roGlobals _ hm0x hne).trans hblk0_g
      rw [hm_g] at hpb0; cases hpb0; rw [hpp0] at hro; cases hro.1
    · obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := hlib.2.1.1 _ blk0 hblk0_g hne
      have hm_g := (hlib.2.2.roGlobals _ hm0x hne).trans hblk0_g
      rw [hm_g] at hhb0; cases hhb0; rw [hhp0] at hro; cases hro.1
  have hpres_st : PreservesOutsideRange m m3 dw.stBid (Int64.ofNat 5960) 4 := by
    rcases hs0.blk_some with ⟨stblk0, hstb0⟩
    rcases shb2.sh.sAt.blk_some with ⟨stblk3, hstb3⟩
    have hstb2 : m2.blocks dw.stBid = some stblk0 := hm2_st.trans hstb0
    obtain ⟨hmeta_st, hby_st⟩ := shb2.bytesOut stblk0 stblk3 hstb2 hstb3
    refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
    · rw [hstb0] at hb; cases hb; exact ⟨stblk3, hstb3, hmeta_st⟩
    · rw [hstb0] at hb; cases hb
      refine ⟨stblk3, hstb3, fun idx hout => hby_st idx (fun f hf hmem => ?_)⟩
      simp only [List.mem_singleton] at hmem
      have hfeq := hok_d.field?_of_mem hf
      rw [hmem] at hfeq
      have hsl_fd : internalStateSchema.field? "slid" =
          some ⟨"slid", 5960, .int .i32, 4, 4⟩ := by deflate_schema_field_tac
      rw [hsl_fd] at hfeq; cases hfeq
      have h5960 : (Int64.ofNat 5960).toInt = 5960 := by decide
      rw [show (0 : Int64).toInt.toNat = 0 from rfl, Nat.zero_add]
      rw [h5960] at hout; dsimp only at *; omega
  have hnp_pv3 : NonPtrBytes m3 dw.prevBid (2 * wsize) :=
    let ⟨blk_p, hb_p, hby_p⟩ := hnp_pv2
    ⟨blk_p, hm3_pv.trans hb_p, hby_p⟩
  refine ⟨⟨rfl, rfl, hlib3, dw, .ptr dw.stBid 0, wsize, hsize, rfl, rfl,
    r_ws, r_hs, r_pv, r_hd,
    shb2.sh.sAt.readIntField?_i32 rfl (by deflate_schema_field_tac) hslid_fv rfl,
    fun fld hne => (shb2.sh.readField?_unchanged hcomp_d rfl (by simp [hne])).trans
      (readField?_congr_block prog.tags hm2_st),
    hpres_st, hnp_pv3,
    fun i hi hv hrv => by
      rw [readVal_eq_of_blocks_eq prog.tags hm3_hd]
      exact (hhd_slid i hi).2 hv hrv,
    fun j hj => by
      have hm1_eq : Sem.readVal prog.tags m1 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) :=
        readVal_eq_of_blocks_eq prog.tags (hmut_hd.2.1 dw.prevBid hne_ph) _ _
      rw [readVal_eq_of_blocks_eq prog.tags hm3_pv]
      exact ⟨(hpv_slid j hj).1, fun pv hpv => (hpv_slid j hj).2 pv (hm1_eq.trans hpv)⟩,
    LocalEffect.to_framePreserved heff_all (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id),
    ⟨heff_all.1, fun b blk hb hk => by
      have hnm : ¬ (b = dw.stBid ∨ b = dw.prevBid ∨ b = dw.headBid) := by
        rintro (rfl | rfl | rfl)
        · rcases hst_rw with ⟨stblk, hstb, hstk_k, _⟩
          rw [hb] at hstb; cases hstb; rw [hk] at hstk_k; cases hstk_k
        · rw [hb] at hpb0; cases hpb0; rw [hk] at hpk0; cases hpk0
        · rw [hb] at hhb0; cases hhb0; rw [hk] at hhk0; cases hhk0
      have heq := heff_all.2.2.1 b (by simp [hb]) (touchesBlock_nil b) hnm id
      exact ⟨fun _ => heq.trans hb, ⟨blk, heq.trans hb, hk⟩⟩⟩,
    LocalEffect.to_noHeapLeak heff_all (fun _ hf => False.elim hf)⟩,
    dw, rfl, r_pv, r_hd, heff_all⟩

theorem slideHash_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      deflateTU_fn_slide_hash (slideHashAnn prog)
      (SlideHashPre' prog gEnv m0 os0)
      (FrozenSlideHashPost' prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, dw, sPtr, wsize, hsize, hblk0, rfl, rfl,
    hnd, hst_rw, htc, r_ws, r_hs, hw512, hw32k, hh256, hh64k,
    r_pv, hpv_rw, hpv_even, hpv_np, r_hd, hhb0, hhk0, hhp0, hhsz0, _, hheven0, hhd_init⟩
  have hok_d := internalStateLayoutOK_of_init h
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd'.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd'.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd'.2.2.1.1
  rcases hpv_rw with ⟨pblk0, hpb0, hpk0, hpp0, hpsz0, _⟩
  have hpeven0 := hpv_even pblk0 hpb0
  have hnp_hd0 := nonPtrBytes_of_all_u16_some hhb0 hhsz0 hhd_init
  obtain ⟨hw_lt32, hws_rv⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ws
  obtain ⟨hh_lt32, hhs_rv⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_hs
  have hpv_rv := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_pv
  have hhd_rv := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_hd
  have hs0 := ((TypedCell.to_structAt_empty hok_d htc).withField (fld := "w_size") (by deflate_schema_field_tac) (by exact hws_rv)
    |>.withField (fld := "hash_size") (by deflate_schema_field_tac) (by exact hhs_rv)
    |>.withField (fld := "prev") (by deflate_schema_field_tac) (by exact hpv_rv)
    |>.withField (fld := "head") (by deflate_schema_field_tac) (by exact hhd_rv))
  dsimp only [slideHashAnn, slideHashAnnCfg, deflateTU_fn_slide_hash,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  -- Declarations: `unsigned n, m; Posf *p; uInt wsize = s->w_size;`
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.any_cons, List.any_nil, List.contains_nil, Bool.or_false, 
    Bool.false_eq_true, ↓reduceIte]
  simp only [vcStmtGen_decls_mk, List.map_cons, List.map_nil, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val, list_lookup_nil]
  refine ⟨by decide, by decide, trivial, by decide, by decide, trivial, ?_⟩
  try rw [contPost_normal_mk]
  rw [vcStmtListGen_cons_mk]
  try simp only []
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val, list_lookup_nil]
  refine ⟨by decide, by decide, trivial, ?_⟩
  try rw [contPost_normal_mk]
  rw [vcStmtListGen_cons_mk]
  try simp only []
  rw [vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  apply sh1_vcExprR_arrow hs0
  focus reg_lookup_tac
  focus decide
  focus decide
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _ hp; cases hp)
  focus vc_field_vals_tac
  have hws_id : BitVec.ofInt 32 ((BitVec.ofNat 32 wsize).toNat : Int) = BitVec.ofNat 32 wsize := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hws_mod : (wsize : Int) % 4294967296 = wsize := Int.emod_eq_of_lt (by omega) (by omega)
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat 32 wsize)) ?_ ?_
  · simp [vcPureCast?, CTy.stripConst, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum, hws_mod, BitVec.ofInt_natCast]
  simp only [← sizeofTy_unqual, ← alignofTy_unqual, CTy.unqual, 
    ptrDiffLimit_val, list_lookup_nil]
  refine ⟨by simp only [CTy.unqual, sizeofTy_int]; decide, by simp only [CTy.unqual, alignofTy_int]; decide,
    trivial, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  -- `n = s->hash_size;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply sh1_vcExprR_arrow hs0
  focus reg_lookup_tac
  focus decide
  focus decide
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _ hp; cases hp)
  focus vc_field_vals_tac
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [CTy.isConst]
  refine ⟨by decide, by first | rfl | trivial, by first | rfl | trivial, ?_⟩
  have hhs_mod : (hsize : Int) % 4294967296 = hsize := Int.emod_eq_of_lt (by omega) (by omega)
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat 32 hsize)) ?_ ?_
  · simp [hhs_mod, vcPureCast?, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_natCast]
  refine ⟨⟨_, rfl⟩, fun nv0 hnv0 => ?_⟩
  subst hnv0
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  -- `p = &s->head[n];`
  have hadd_hd := evalPtrAdd_u16_even (cfg := zlibPointerConfig) (tags := prog.tags)
    (el := posfCTy) hhb0 hhsz0 rfl
  have hhs_nat : (BitVec.ofNat 32 hsize).toNat = hsize := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh_lt32]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  unfold vcExprR vcExprL
  apply sh1_vcExprR_arrow hs0
  focus reg_lookup_tac
  focus decide
  focus decide
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _ hp; cases hp)
  focus exact FieldVals.set_self _ _ _
  unfold vcExprR
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, Sem.valAsInt?, IntKind.signed, CTy.isConst, posfCTy, posCTy]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  have hhs_nat' : (BitVec.ofNat IntKind.u32.bits hsize).toNat = hsize := hhs_nat
  dsimp only [posfCTy, posCTy] at hadd_hd
  simp only [Bool.false_eq_true, ↓reduceIte]
  first | rw [hhs_nat, hadd_hd] | rw [hhs_nat', hadd_hd] | (erw [hhs_nat]; rw [hadd_hd])
  dsimp only
  refine ⟨by decide, by first | rfl | trivial, by first | rfl | trivial, ?_⟩
  refine vcCast_of_pure (rv := .ptr dw.headBid (Int64.ofNat (2 * hsize))) ?_ ?_
  · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off_hd hoff_hd => ?_⟩
  subst hoff_hd
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  -- Loop 0: slide `head[0 .. hsize)`
  rw [vcStmtListGen_cons_mk]
  refine vcStmt_u16_slide_doWhile (by omega) hh64k hw512 hw32k hhb0 hhp0 hhsz0 hheven0 hnp_hd0
    (fun m1 mVal1 hmut_hd _ hhd_slid => ?_)
  have hm1_st : m1.blocks dw.stBid = m.blocks dw.stBid := hmut_hd.2.1 dw.stBid hne_sh
  have hm1_pv : m1.blocks dw.prevBid = some pblk0 := (hmut_hd.2.1 dw.prevBid hne_ph).trans hpb0
  have hs1 := hs0.of_blocks_eq hm1_st
  have hnp_pv1 : NonPtrBytes m1 dw.prevBid (2 * wsize) :=
    let ⟨blk_p, hb_p, hby_p⟩ := hpv_np
    ⟨blk_p, (hmut_hd.2.1 dw.prevBid hne_ph).trans hb_p, hby_p⟩
  -- `n = wsize;`
  dsimp only [contPost_normal_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  unfold vcExprR
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, uIntCTy, CTy.unqual, CTy.decay, CTy.isConst]
  refine ⟨by vcp, by vcp, by vcp, by vcp, by vcp, by vcp, ?_⟩
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat 32 wsize)) ?_ ?_
  · simp [vcPureCast?, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum, hws_mod, BitVec.ofInt_natCast]
  refine ⟨⟨_, rfl⟩, fun nv1 hnv1 => ?_⟩
  subst hnv1
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  -- `p = &s->prev[n];`
  have hadd_pv := evalPtrAdd_u16_even (cfg := zlibPointerConfig) (tags := prog.tags)
    (el := posfCTy) hm1_pv hpsz0 rfl
  have hws_nat : (BitVec.ofNat 32 wsize).toNat = wsize := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt32]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  unfold vcExprR vcExprL
  apply sh1_vcExprR_arrow hs1
  focus reg_lookup_tac
  focus decide
  focus decide
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _ hp; cases hp)
  focus (rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
  unfold vcExprR
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, Sem.valAsInt?, IntKind.signed, CTy.isConst, posfCTy, posCTy]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  dsimp only [posfCTy, posCTy] at hadd_pv
  simp only [Bool.false_eq_true, ↓reduceIte]
  first | rw [hws_nat, hadd_pv] | (erw [hws_nat]; rw [hadd_pv])
  dsimp only
  refine ⟨by decide, by first | rfl | trivial, by first | rfl | trivial, ?_⟩
  refine vcCast_of_pure (rv := .ptr dw.prevBid (Int64.ofNat (2 * wsize))) ?_ ?_
  · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off_pv hoff_pv => ?_⟩
  subst hoff_pv
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  -- Loop 1: slide `prev[0 .. wsize)`
  rw [vcStmtListGen_cons_mk]
  refine vcStmt_u16_slide_doWhile (by omega) (by omega) hw512 hw32k hm1_pv hpp0 hpsz0 hpeven0 hnp_pv1
    (fun m2 mVal2 hmut_pv hnp_pv2 hpv_slid => ?_)
  have hm2_st : m2.blocks dw.stBid = m.blocks dw.stBid :=
    (hmut_pv.2.1 dw.stBid hne_sp).trans hm1_st
  have hm2_hd : m2.blocks dw.headBid = m1.blocks dw.headBid :=
    hmut_pv.2.1 dw.headBid hne_ph.symm
  have hs2 := hs0.of_blocks_eq hm2_st
  -- `s->slid = 1;`
  dsimp only [contPost_normal_mk]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  have shb2 : SymHeap1B prog.tags m2 os m2 os dw.stBid 0 internalStateSchema _ [] := SymHeap1B.init hs2
  refine vcExprDiscard_assign_arrow_var_structAt (pty := .ptr defStateCTy) (sty := defStateCTy)
    (by simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, 
          decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])
    (by decide) (by decide) rfl rfl shb2.sh.sAt (by deflate_schema_field_tac) (by decide) ?_
  unfold vcExprR; dsimp only [Sem.ofIntCast]
  shb_eq_step shb2 , "slid"
  rename_i m3
  dsimp only [SymState.exitBlock, SymState.exitFn, freeStack_nil, contPost_normal_mk]
  exact slideHash_assemble_post h hlib hne_sp hne_sh hne_ph hst_rw hpb0 hpk0 hpp0 hhb0 hhk0 hhp0
    r_ws r_hs r_pv r_hd hs0 hmut_hd hm1_pv hmut_pv hnp_pv2 hm2_st hm2_hd shb2
    (FieldVals.set_self _ _ _) hhd_slid hpv_slid

theorem slideHash_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenSlideHashPost' prog gEnv m0 os0 m os args rv m1 os') :
    FrozenSlideHashPost' prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hrv, hos, hlib, dw, sPtr, wsize, hsize, hargs, hsptr,
      r_ws, r_hs, r_pv, r_hd, r_slid, hunch, hpres, hnp, hhd_s, hpv_s, hfp, hsp, hnhl⟩,
      dw2, hargs2, r_pv2, r_hd2, heff⟩
  subst hsptr
  refine ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib, dw, .ptr dw.stBid 0, wsize, hsize,
    hargs, rfl, r_ws, r_hs, r_pv, r_hd,
    (readIntField?_congr_block prog.tags (hblks dw.stBid)).trans r_slid,
    fun fld hne => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hunch fld hne),
    PreservesOutsideRange.congr_blocks_right hblks hpres,
    let ⟨blk, hb, hby⟩ := hnp; ⟨blk, (hblks dw.prevBid).trans hb, hby⟩,
    fun i hi hv hrv0 => (readVal_eq_of_blocks_eq prog.tags (hblks dw.headBid) _ _).trans (hhd_s i hi hv hrv0),
    fun j hj => by
      rw [readVal_eq_of_blocks_eq prog.tags (hblks dw.prevBid)]
      exact hpv_s j hj,
    FramePreserved.congr_blocks_right hblks hfp,
    StackPostPreserved.congr_blocks_right hle hblks hsp,
    NoHeapLeak.congr_blocks_right hblks hnhl⟩,
    dw2, hargs2, r_pv2, r_hd2, heff.post_ext hle hblks⟩

theorem slideHash_pre_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : SlideHashPre' prog gEnv m0 os0 m_clean os args) :
    SlideHashPre' prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, dw, sPtr, wsize, hsize, hblk, rfl, rfl, hnd, hst_rw, htc,
    r_ws, r_hs, hw512, hw32k, hh256, hh64k, r_pv, hpv_rw, hpv_even, hpv_np,
    r_hd, hhb, hhk, hhp, hhsz, hhal, hheven, hhd_init⟩
  rcases hst_rw with ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩
  rcases hpv_rw with ⟨pblk, hpb, hpk, hpp, hpsz, hpal⟩
  have hst_some : (m_clean.blocks dw.stBid).isSome = true := by simp [hstb]
  have hhd_some : (m_clean.blocks dw.headBid).isSome = true := by simp [hhb]
  have hpv_eq := hslot.agree dw.prevBid (hslot.not_mem_of_some hpb)
  refine ⟨hslot.libGlobalsOk hlib, dw, .ptr dw.stBid 0, wsize, hsize, hblk, rfl, rfl, hnd,
    ⟨stblk, hslot.blocks_eq_of_some hstb, hstk, hstp, hstsz, hstal⟩,
    hslot.typedCell htc,
    hslot.readNatField?_of_some hst_some r_ws,
    hslot.readNatField?_of_some hst_some r_hs,
    hw512, hw32k, hh256, hh64k,
    hslot.readField?_of_some hst_some r_pv,
    ⟨pblk, hslot.blocks_eq_of_some hpb, hpk, hpp, hpsz, hpal⟩,
    fun pblk' hpb' => hpv_even pblk' (hpv_eq ▸ hpb'),
    let ⟨blk, hb, hby⟩ := hpv_np; ⟨blk, hslot.blocks_eq_of_some hb, hby⟩,
    hslot.readField?_of_some hst_some r_hd,
    hslot.blocks_eq_of_some hhb, hhk, hhp, hhsz, hhal, hheven,
    fun i hi => let ⟨hv, hrv⟩ := hhd_init i hi; ⟨hv, hslot.readVal_of_some hhd_some hrv⟩⟩

theorem slideHash_post_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m)
    (_hp : SlideHashPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenSlideHashPost' prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases hpo with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsp, _⟩, _⟩
  exact ⟨hsp.1, fun b _ blk hb hk => (hsp.2 b blk hb hk).1 id,
    fun b blk hb hk => (hsp.2 b blk hb hk).2⟩

theorem slideHash_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : SlideHashPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenSlideHashPost' prog gEnv m0 os0 m os args rv m_after os') :
    FrozenSlideHashPost' prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hp with ⟨hlib_c, dw0, _, wsize0, hsize0, hblk0, rfl, rfl, _,
    ⟨stblk0, hstb0, hstk0, _⟩, _, r_ws0, r_hs0, _, _, _, _, r_pv0,
    ⟨pblk0, hpb0, hpk0, _⟩, _, _, r_hd0, hhb0, hhk0, _⟩
  rcases hpo with ⟨⟨hrv, hos, hlib_a, dw1, _, wsize, hsize, hargs1, hsptr1,
      r_ws, r_hs, r_pv, r_hd, r_slid, hunch, hpres, hnp_a, hhd_s, hpv_s, _, _, _⟩,
      dw2, hargs2, r_pv2, r_hd2, heff⟩
  subst hsptr1
  injection hargs1 with e1; have hst01 : dw0.stBid = dw1.stBid := (Val.ptr.inj e1).1
  injection hargs2 with e2; have hst02 : dw0.stBid = dw2.stBid := (Val.ptr.inj e2).1
  have hst_not_bs := hslot.not_mem_of_some hstb0
  have hpv_not_bs := hslot.not_mem_of_some hpb0
  have hhd_not_bs := hslot.not_mem_of_some hhb0
  have hst_eq_mc := hslot.agree dw0.stBid hst_not_bs
  have hst_eq_mc2 := hst02 ▸ hst_eq_mc
  have hpv_eq_mc := hslot.agree dw0.prevBid hpv_not_bs
  have hhd_eq_mc := hslot.agree dw0.headBid hhd_not_bs
  have hpv01 : dw0.prevBid = dw1.prevBid := by
    have e := ((readField?_congr_block prog.tags hst_eq_mc).trans r_pv0).symm.trans (hst01 ▸ r_pv)
    exact (Val.ptr.inj (Option.some.inj e)).1
  have hhd01 : dw0.headBid = dw1.headBid := by
    have e := ((readField?_congr_block prog.tags hst_eq_mc).trans r_hd0).symm.trans (hst01 ▸ r_hd)
    exact (Val.ptr.inj (Option.some.inj e)).1
  have hpv02 : dw0.prevBid = dw2.prevBid := by
    have e := ((readField?_congr_block prog.tags hst_eq_mc).trans r_pv0).symm.trans (hst02 ▸ r_pv2)
    exact (Val.ptr.inj (Option.some.inj e)).1
  have hhd02 : dw0.headBid = dw2.headBid := by
    have e := ((readField?_congr_block prog.tags hst_eq_mc).trans r_hd0).symm.trans (hst02 ▸ r_hd2)
    exact (Val.ptr.inj (Option.some.inj e)).1
  have hws_eq : wsize = wsize0 :=
    Option.some.inj ((hst01 ▸ r_ws).symm.trans ((readNatField?_congr_block prog.tags hst_eq_mc).trans r_ws0))
  have hhs_eq : hsize = hsize0 :=
    Option.some.inj ((hst01 ▸ r_hs).symm.trans ((readNatField?_congr_block prog.tags hst_eq_mc).trans r_hs0))
  subst hws_eq hhs_eq
  have heff_d := LocalEffect.post_drop hslot heff (fun _ _ hf => False.elim hf)
  have heff_d1 : LocalEffect m_clean (dropBlks m_after bs) os os' []
      (fun b => b = dw1.stBid ∨ b = dw1.prevBid ∨ b = dw1.headBid) (fun _ => False) (fun _ => False) := by
    simpa [← hst02, ← hpv02, ← hhd02, hst01, hpv01, hhd01] using heff_d
  have hst_drop : (dropBlks m_after bs).blocks dw1.stBid = m_after.blocks dw1.stBid :=
    dropBlks_blocks_not_mem m_after bs (hst01 ▸ hst_not_bs)
  have hpv_drop : (dropBlks m_after bs).blocks dw1.prevBid = m_after.blocks dw1.prevBid :=
    dropBlks_blocks_not_mem m_after bs (hpv01 ▸ hpv_not_bs)
  have hhd_drop : (dropBlks m_after bs).blocks dw1.headBid = m_after.blocks dw1.headBid :=
    dropBlks_blocks_not_mem m_after bs (hhd01 ▸ hhd_not_bs)
  refine ⟨⟨hrv, hos, hslot.drop_libGlobalsOk hlib_c hlib_a,
    dw1, .ptr dw1.stBid 0, wsize, hsize, by rw [hst01], rfl,
    hst01 ▸ r_ws0, hst01 ▸ r_hs0,
    hst01 ▸ hpv01 ▸ r_pv0, hst01 ▸ hhd01 ▸ r_hd0,
    (readIntField?_congr_block prog.tags hst_drop).trans r_slid,
    fun fld hne => by
      rw [readField?_congr_block prog.tags hst_drop, hunch fld hne,
          readField?_congr_block prog.tags (hst01 ▸ hst_eq_mc)],
    hslot.drop_preservesOutsideRange (hst01 ▸ hst_not_bs) hpres,
    let ⟨blk, hb, hby⟩ := hnp_a; ⟨blk, hpv_drop.trans hb, hby⟩,
    fun i hi hv hrv0 => by
      rw [readVal_eq_of_blocks_eq prog.tags hhd_drop]
      exact hhd_s i hi hv ((readVal_eq_of_blocks_eq prog.tags (hhd01 ▸ hhd_eq_mc) _ _).trans hrv0),
    fun j hj => by
      rw [readVal_eq_of_blocks_eq prog.tags hpv_drop]
      exact ⟨(hpv_s j hj).1, fun pv hpv0 =>
        (hpv_s j hj).2 pv ((readVal_eq_of_blocks_eq prog.tags (hpv01 ▸ hpv_eq_mc) _ _).trans hpv0)⟩,
    LocalEffect.to_framePreserved heff_d1 (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id),
    ⟨heff_d1.1, fun b blk hb hk => by
      have hnm : ¬ (b = dw1.stBid ∨ b = dw1.prevBid ∨ b = dw1.headBid) := by
        rintro (rfl | rfl | rfl)
        · rw [← hst01, hstb0] at hb; cases hb; rw [hk] at hstk0; cases hstk0
        · rw [← hpv01, hpb0] at hb; cases hb; rw [hk] at hpk0; cases hpk0
        · rw [← hhd01, hhb0] at hb; cases hb; rw [hk] at hhk0; cases hhk0
      have heq := heff_d1.2.2.1 b (by simp [hb]) (touchesBlock_nil b) hnm id
      exact ⟨fun _ => heq.trans hb, ⟨blk, heq.trans hb, hk⟩⟩⟩,
    LocalEffect.to_noHeapLeak heff_d1 (fun _ hf => False.elim hf)⟩,
    dw2, by rw [hst02],
    by rw [← readField?_congr_block prog.tags hst_eq_mc2]; exact r_pv2,
    by rw [← readField?_congr_block prog.tags hst_eq_mc2]; exact r_hd2,
    heff_d⟩

/-- Verified `FrozenCallSpec` for `slide_hash` matching `SlideHashPre'` / `FrozenSlideHashPost'`. -/
noncomputable def slideHashSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_slide_hash
      (SlideHashPre' prog gEnv m0 os0)
      (FrozenSlideHashPost' prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    deflateTU_fn_slide_hash (slideHashAnn prog)
    (SlideHashPre' prog gEnv m0 os0)
    (FrozenSlideHashPost' prog gEnv m0 os0)
    h.prog_fns_slide_hash (slideHashAnn_erase prog)
    (fun p hp => by simp [deflateTU_fn_slide_hash] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hpo => hpo.1.1⟩)
    slideHash_post_ext
    slideHash_pre_mono
    slideHash_post_stack
    slideHash_post_drop
    (slideHash_vcFn h userExt)

end Zlib.Proof
