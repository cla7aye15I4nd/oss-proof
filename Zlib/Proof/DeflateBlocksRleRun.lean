import Zlib.Proof.DeflateBlocksRleGuard

/-!
# `deflate_rle` run loop `do {} while (prev == *++scan && ... && scan < strend)`
(`Zlib.Proof.DeflateBlocksRleRun`)

Over-approximating (safety) treatment as for `longest_match`: every exit `scan = a + i`,
`1 ≤ i ≤ 256`, is covered.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem rl_ofNat_toInt {n : Nat} (h : n < 2 ^ 63) : (Int64.ofNat n).toInt = (n : Int) :=
  int64_ofNat_toInt_dw h

theorem rl_ofNat_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have := congrArg Int64.toInt h
  rw [rl_ofNat_toInt ha, rl_ofNat_toInt hb] at this
  omega

theorem rl_vcBinary_ptrCmp {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {x y : Nat}
    {op : BinOp} (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    {K : Val → CTy → Prop}
    (hb : m.blocks b = some blk) (hx : x ≤ blk.size) (hy : y ≤ blk.size)
    (hk : K (.int .i32 (if Sem.cmpOrd op (x : Int) (y : Int) then 1 else 0)) (.int .i32)) :
    vcBinary zlibPointerConfig tags m op (.ptr b (Int64.ofNat x)) (.ptr bytefCTy_rl)
      (.ptr b (Int64.ofNat y)) (.ptr bytefCTy_rl) K := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hxi := rl_ofNat_toInt (n := x) (by omega)
  have hyi := rl_ofNat_toInt (n := y) (by omega)
  rcases hop with rfl | rfl | rfl | rfl <;>
  · change match Option.map (·, CTy.int .i32) (Sem.evalPtrCmp m _ (.ptr b (Int64.ofNat x))
        (.ptr b (Int64.ofNat y))) with
      | some (rv, rt) => K rv rt | none => False
    unfold Sem.evalPtrCmp
    simp only [beq_self_eq_true, guard_true, hb, bind, Option.bind, pure, Pure.pure,
      Option.map, hxi, hyi]
    have hg2 : (decide (0 ≤ (x : Int)) && decide ((x : Int) ≤ (blk.size : Int)) &&
        decide (0 ≤ (y : Int)) && decide ((y : Int) ≤ (blk.size : Int))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hg2, guard, ↓reduceIte]
    exact hk

theorem rl_regEnv_set_set (r : RegEnv) (x : String) (v v' : Val) (t t' : CTy) :
    (r.set x v t).set x v' t' = r.set x v' t' := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, w, ty⟩
    by_cases hy : (y == x) = true
    · simp [RegEnv.set_cons, hy]
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      simp [RegEnv.set_cons, hyf, ih]

theorem rl_regEnv_set_of_lookup {r : RegEnv} {x : String} {v : Val} {t : CTy}
    (h : r.lookup x = some (v, t)) : r.set x v t = r := by
  induction r with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨y, w, ty⟩
    by_cases hy : (y == x) = true
    · simp only [RegEnv.lookup_cons, hy, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hyx : y = x := by simpa using hy
      subst hyx
      simp [RegEnv.set_cons]
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      simp only [RegEnv.lookup_cons, hyf, Bool.false_eq_true, ↓reduceIte] at h
      simp [RegEnv.set_cons, hyf, ih h]


def rlSetS (r0 : RegEnv) (wb : BlockId) (a : Nat) : RegEnv :=
  r0.set "scan" (.ptr wb (Int64.ofNat a)) rleBytePtrTyS

theorem rl_setS_lookup_scan {r0 : RegEnv} {wb : BlockId} {a : Nat} {v : Val} {t : CTy}
    (h : r0.lookup "scan" = some (v, t)) :
    (rlSetS r0 wb a).lookup "scan" = some (.ptr wb (Int64.ofNat a), rleBytePtrTyS) :=
  RegEnv.lookup_set_eq _ h

theorem rl_setS_lookup_ne {r0 : RegEnv} {wb : BlockId} {a : Nat} {x : String} (hx : "scan" ≠ x) :
    (rlSetS r0 wb a).lookup x = r0.lookup x := RegEnv.lookup_set_ne _ _ _ hx

theorem rl_setS_step (r0 : RegEnv) (wb : BlockId) (a a' : Nat) :
    (rlSetS r0 wb a).set "scan" (.ptr wb (Int64.ofNat a')) rleBytePtrTyS = rlSetS r0 wb a' :=
  rl_regEnv_set_set _ _ _ _ _ _

def rlChainE : Nat → CExpr
  | 0 => rlCmpE
  | n + 1 => .logAnd (rlChainE n) rlCmpE

def rlKB (P Q : SymState → Prop) : Val → CTy → SymState → List String →
    List (BlockId × Int64 × Nat) → Prop :=
  fun vc _ s3 _ _ => vcBranch vc (P s3) (Q s3)

theorem rl_vcBranch_both {v : Val} {k : IntKind} {bv : BitVec k.bits} {P Q : Prop}
    (hv : v = .int k bv) (hp : P) (hq : Q) : vcBranch v P Q := by
  subst hv; rw [vcBranch_int]; exact ⟨fun _ => hp, fun _ => hq⟩

theorem rl_vc_cmp_any {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r0 : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {wb : BlockId} {wblk : Block} {a lim : Nat} {P : BitVec 32} {vs : Val} {ts : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hp : r0.lookup "prev" = some (.int .u32 P, .typedef "uInt" (.int .u32)))
    (hs0 : r0.lookup "scan" = some (vs, ts))
    (hpm : "prev" ∉ mv) (hsm : "scan" ∉ mv)
    (hb : m.blocks wb = some wblk) (hlim : lim ≤ wblk.size)
    (hinit : ∀ j < lim, ∃ u : UInt8, wblk.bytes j = .byte u) (ha : a + 1 < lim)
    (hK : ∀ bv : BitVec 32, K (.int .i32 bv) (.int .i32)
      { regs := rlSetS r0 wb (a + 1), stack := stk, mem := m, os := os } ("scan" :: mv) []) :
    vcExprR prog zlibPointerConfig contracts baseEnv
      { regs := rlSetS r0 wb a, stack := stk, mem := m, os := os } mv [] rlCmpE K := by
  obtain ⟨u, hu⟩ := hinit (a + 1) ha
  obtain ⟨v, hv⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hb (by omega) hu
  refine rl_cmp_step (o := a) ((rl_setS_lookup_ne (by decide)).trans hp) (rl_setS_lookup_scan hs0) hpm hsm hb
    (by omega) hv (fun c _ => ?_)
  rw [rl_setS_step]
  exact hK _

theorem rl_chain {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r0 : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {wb : BlockId} {wblk : Block} {lim : Nat} {P : BitVec 32} {vs : Val} {ts : CTy}
    (hp : r0.lookup "prev" = some (.int .u32 P, .typedef "uInt" (.int .u32)))
    (hs0 : r0.lookup "scan" = some (vs, ts))
    (hb : m.blocks wb = some wblk) (hlim : lim ≤ wblk.size)
    (hinit : ∀ j < lim, ∃ u : UInt8, wblk.bytes j = .byte u) :
    ∀ (n a : Nat) (Pc Q : SymState → Prop),
      a + n + 1 < lim →
      (∀ i, 1 ≤ i → i ≤ n + 1 →
        Q { regs := rlSetS r0 wb (a + i), stack := stk, mem := m, os := os }) →
      Pc { regs := rlSetS r0 wb (a + n + 1), stack := stk, mem := m, os := os } →
      vcExprR prog zlibPointerConfig contracts baseEnv
        { regs := rlSetS r0 wb a, stack := stk, mem := m, os := os } [] [] (rlChainE n) (rlKB Pc Q)
  | 0, a, Pc, Q, ha, hQ, hP => by
    refine rl_vc_cmp_any hp hs0 (by simp) (by simp) hb hlim hinit (by omega) (fun bv => ?_)
    exact rl_vcBranch_both rfl hP (hQ 1 (Nat.le_refl _) (Nat.le_refl _))
  | n + 1, a, Pc, Q, ha, hQ, hP => by
    show vcExprR prog zlibPointerConfig contracts baseEnv
      { regs := rlSetS r0 wb a, stack := stk, mem := m, os := os } [] []
      (.logAnd (rlChainE n) rlCmpE) (rlKB Pc Q)
    rw [vcExprR_logAnd_mk]
    refine rl_chain hp hs0 hb hlim hinit n a
      (fun s1 => vcExprR prog zlibPointerConfig contracts baseEnv s1 [] [] rlCmpE
        (fun v2 _ s2 mv2 mh2 => vcBranch v2 (rlKB Pc Q (.int .i32 1) (.int .i32) s2 mv2 mh2)
          (rlKB Pc Q (.int .i32 0) (.int .i32) s2 mv2 mh2)))
      (fun s1 => rlKB Pc Q (.int .i32 0) (.int .i32) s1 [] []) (by omega) ?_ ?_
    · intro i hi1 hi2
      exact vcBranch_int_eq_zero rfl (hQ i hi1 (by omega))
    · refine rl_vc_cmp_any hp hs0 (by simp) (by simp) hb hlim hinit (by omega) (fun bv => ?_)
      have e1 : a + n + 1 + 1 = a + (n + 1) + 1 := by omega
      rw [e1]
      have hq := hQ (n + 1 + 1) (by omega) (Nat.le_refl _)
      rw [show a + (n + 1 + 1) = a + (n + 1) + 1 by omega] at hq
      exact rl_vcBranch_both rfl (rl_vcBranch_both rfl hP hq) (rl_vcBranch_both rfl hP hq)

def rlInnerCondE : CExpr :=
  .logAnd (rlChainE 7) (.binary .lt (.var "scan") (.var "strend"))

def rleScanMeas (s : SymState) : Nat :=
  match s.regs.lookup "strend", s.regs.lookup "scan" with
  | some (.ptr _ o1, _), some (.ptr _ o2, _) => (o1.toInt - o2.toInt).toNat
  | _, _ => 0

def rleScanInv (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (wb : BlockId) (a j : Nat),
    s0.regs.lookup "scan" = some (.ptr wb (Int64.ofNat a), rleBytePtrTyS) ∧
    s1.regs = rlSetS s0.regs wb (a + 8 * j) ∧
    s1.stack = s0.stack ∧ s1.mem = s0.mem ∧ s1.os = s0.os ∧ j < 32 ∧ n = 256 - 8 * j ∧
    a + 256 < 2 ^ 63

theorem rl_setS_self {r : RegEnv} {wb : BlockId} {a : Nat}
    (hs : r.lookup "scan" = some (.ptr wb (Int64.ofNat a), rleBytePtrTyS)) : rlSetS r wb a = r :=
  rl_regEnv_set_of_lookup hs

theorem rl_innerMeas_eq {r : RegEnv} {wb : BlockId} {a x : Nat} {stk : Env} {m : Mem} {os : OSState}
    {sv : CTy} (hstr : r.lookup "strend" = some (.ptr wb (Int64.ofNat (a + 256)), sv))
    (hls : ∃ vt, r.lookup "scan" = some vt) (hx : x ≤ a + 256) (ha : a + 256 < 2 ^ 63) :
    rleScanMeas { regs := rlSetS r wb x, stack := stk, mem := m, os := os } = a + 256 - x := by
  obtain ⟨⟨vs, ts⟩, hls⟩ := hls
  unfold rleScanMeas
  rw [rl_setS_lookup_ne (by decide), hstr, rl_setS_lookup_scan hls]
  dsimp only
  rw [rl_ofNat_toInt ha, rl_ofNat_toInt (by omega)]
  omega

/-- The run loop: reads `window[scan+1 .. strend]`; every exit `scan = a + i` (`1 ≤ i ≤ 256`). -/
theorem rl_inner_doWhile {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {wb : BlockId} {wblk : Block} {a lim : Nat} {P : BitVec 32}
    (hp : r.lookup "prev" = some (.int .u32 P, .typedef "uInt" (.int .u32)))
    (hls : r.lookup "scan" = some (.ptr wb (Int64.ofNat a), rleBytePtrTyS))
    (hstr : r.lookup "strend" = some (.ptr wb (Int64.ofNat (a + 256)), rleBytePtrTyS))
    (hb : m.blocks wb = some wblk) (hlim : lim ≤ wblk.size)
    (hinit : ∀ j < lim, ∃ u : UInt8, wblk.bytes j = .byte u)
    (ha : a + 256 < lim)
    (hpost : ∀ i, 1 ≤ i → i ≤ 256 →
      k.normal { regs := rlSetS r wb (a + i), stack := stk, mem := m, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy k
      { regs := r, stack := stk, mem := m, os := os }
      (.doWhileLoop (.block []) rlInnerCondE rleScanInv rleScanMeas) := by
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  rw [vcStmtGen_doWhileLoop_mk]
  simp only [↓reduceIte]
  refine ⟨⟨wb, a, 0, hls, by rw [Nat.mul_zero, Nat.add_zero, rl_setS_self hls],
    rfl, rfl, rfl, by omega, ?_, by omega⟩, fun n s1 hinv => ?_⟩
  · have := rl_innerMeas_eq (stk := stk) (m := m) (os := os) hstr ⟨_, hls⟩ (Nat.le_add_right a 256) (by omega)
    rw [rl_setS_self hls] at this
    omega
  rcases hinv with ⟨wb', a', j, hls', hr1, hs1, hm1, ho1, hj, hn, ha63⟩
  rw [hls] at hls'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq] at hls'
  obtain ⟨⟨rfl, hae⟩, -⟩ := hls'
  have hae' := rl_ofNat_inj (by omega) (by omega) hae
  subst hae'
  obtain ⟨regs1, stk1, mem1, os1⟩ := s1
  simp only at hr1 hs1 hm1 ho1
  subst regs1 stk1 mem1 os1
  rw [vcStmtGen_block_nil_mk, contPost_normal_mk]
  try dsimp only
  unfold rlInnerCondE
  rw [vcExprR_logAnd_mk]
  refine rl_chain (Pc := fun s1 => vcExprR prog zlibPointerConfig contracts baseEnv s1 [] []
        (.binary .lt (.var "scan") (.var "strend"))
        (fun v2 _ s2 mv2 mh2 => vcBranch v2
          (rlKB (fun s3 => rleScanMeas s3 < n ∧ rleScanInv { regs := r, stack := stk, mem := m, os := os } (rleScanMeas s3) s3) k.normal (.int .i32 1) (.int .i32) s2 mv2 mh2)
          (rlKB (fun s3 => rleScanMeas s3 < n ∧ rleScanInv { regs := r, stack := stk, mem := m, os := os } (rleScanMeas s3) s3) k.normal (.int .i32 0) (.int .i32) s2 mv2 mh2)))
      (Q := fun s1 => rlKB (fun s3 => rleScanMeas s3 < n ∧ rleScanInv { regs := r, stack := stk, mem := m, os := os } (rleScanMeas s3) s3) k.normal (.int .i32 0) (.int .i32) s1 [] [])
      hp hls hb hlim hinit 7 (a + 8 * j) (by omega) ?_ ?_
  · intro i hi1 hi2
    refine vcBranch_int_eq_zero rfl ?_
    have := hpost (8 * j + i) (by omega) (by omega)
    rw [show a + (8 * j + i) = a + 8 * j + i by omega] at this
    exact this
  · -- `scan < strend`
    rw [vcExprR_binary_mk, vcExprR_var_mk, rl_setS_lookup_scan hls]
    refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
    dsimp only
    rw [vcExprR_var_mk, rl_setS_lookup_ne (by decide), hstr]
    refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
    dsimp only [rleBytePtrTyS, CTy.decay]
    refine rl_vcBinary_ptrCmp (Or.inl rfl) hb (by omega) (by omega) ?_
    by_cases hlt : a + 8 * j + 7 + 1 < a + 256
    · have hc : Sem.cmpOrd .lt ((a + 8 * j + 7 + 1 : Nat) : Int) ((a + 256 : Nat) : Int) = true := by
        unfold Sem.cmpOrd; exact decide_eq_true (by omega)
      rw [hc]
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ⟨?_, ?_⟩)
      · rw [rl_innerMeas_eq hstr ⟨_, hls⟩ (by omega) (by omega)]; omega
      · refine ⟨wb, a, j + 1, hls, ?_, rfl, rfl, rfl, by omega, ?_, by omega⟩
        · rw [show a + 8 * (j + 1) = a + 8 * j + 7 + 1 by omega]
        · rw [rl_innerMeas_eq hstr ⟨_, hls⟩ (by omega) (by omega)]; omega
    · have hc : Sem.cmpOrd .lt ((a + 8 * j + 7 + 1 : Nat) : Int) ((a + 256 : Nat) : Int) = false := by
        unfold Sem.cmpOrd; exact decide_eq_false (by omega)
      rw [hc]
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      have := hpost (8 * j + 8) (by omega) (by omega)
      rw [show a + (8 * j + 8) = a + 8 * j + 7 + 1 by omega] at this
      exact this

def rleMlAssignS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match rleRunThenS prog gEnv m0 os0 rleScanInv rleScanMeas with
  | .block [_, _, c, _] => c
  | _ => .nop

def rleClampS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match rleRunThenS prog gEnv m0 os0 rleScanInv rleScanMeas with
  | .block [_, _, _, d] => d
  | _ => .nop

theorem rleRunThen_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    rleRunThenS prog gEnv m0 os0 rleScanInv rleScanMeas =
      .block [.expr (.assign .eq (.var "strend")
          (.binary .add (.binary .add ((CExpr.var "s").arrow "window") ((CExpr.var "s").arrow "strstart")) (.lit 258))),
        .doWhileLoop (.block []) rlInnerCondE rleScanInv rleScanMeas,
        rleMlAssignS prog gEnv m0 os0, rleClampS prog gEnv m0 os0] := rfl

/-- Narrowed: `match_length = MAX_MATCH - (uInt)(strend - scan); if (match_length > lookahead) ...`
after the run loop left `scan = strstart + 2 + i` (`1 ≤ i ≤ 256`). -/
def RleRunPostVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m ma : Mem) (os : OSState) (n look ss i : Nat) (stBid wb : BlockId)
    (flush : BitVec IntKind.i32.bits) (v0 : BitVec 8),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffMidS rleScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    BlkMut m ma stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags ma stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 0) →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look → 3 ≤ look →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss → 0 < ss →
    readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0) →
    1 ≤ i → i ≤ 256 →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      RleScanned prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := rlSetS ((((((r.set "scan" (rlScanP wb (ss - 1)) rleBytePtrTyS).set "prev"
          (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) (.typedef "uInt" (.int .u32))).set "scan"
          (rlScanP wb (ss - 1 + 1)) rleBytePtrTyS).set "scan" (rlScanP wb (ss - 1 + 1 + 1)) rleBytePtrTyS).set "scan"
          (rlScanP wb (ss - 1 + 1 + 1 + 1)) rleBytePtrTyS).set "strend" (.ptr wb (Int64.ofNat (ss + 258))) rleBytePtrTyS) wb (ss + 2 + i),
        stack := [], mem := ma, os := os }
      [rleMlAssignS prog gEnv m0 os0, rleClampS prog gEnv m0 os0]

theorem rleRunVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hP : RleRunPostVC prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    RleRunVC prog gEnv m0 os0 userExt ffw ftfb ffp flm rleScanInv rleScanMeas := by
  intro K s0 r m ma os n look ss stBid wb flush v0 hl1 hl2 hr0 hs0 hmid hbm hrd hlk h3 hss h0 hwin hv0 hN
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hmid0 := hmid
  obtain ⟨_, _, hregs, _, stBid', flush', hl1', hl2', hpre, _, _, _, ⟨⟨ssH, hwH, rssH, rhwH, hhw⟩, _⟩, hty⟩ := hmid0
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hpre rssH rhwH hty
  have essH : ssH = ss := Option.some.inj (rssH.symm.trans hss)
  subst essH
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wbk, wbytes⟩
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
  rw [wbk] at hwb'; cases hwb'
  have ewb := hwin.symm.trans w10
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at ewb
  subst ewb
  have ehw : hwS = hwH := Option.some.inj (q15.symm.trans rhwH)
  have ess : ssS = ssH := Option.some.inj (q5.symm.trans hss)
  subst ehw ess
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hwbA : ma.blocks dw.winBid = some wblk := (hbm.otherEq _ (fun e => hnd.1.1 e.symm)).trans wbk
  obtain ⟨u1, hu1⟩ := wbytes (ssS) (by omega)
  obtain ⟨u2, hu2⟩ := wbytes (ssS + 1) (by omega)
  obtain ⟨u3, hu3⟩ := wbytes (ssS + 2) (by omega)
  obtain ⟨v1, hv1⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hwbA (by omega) hu1
  obtain ⟨v2, hv2⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hwbA (by omega) hu2
  obtain ⟨v3, hv3⟩ := hb_readVal_u8 (tags := prog.tags) (ty := bytefCTy_rl) rfl hwbA (by omega) hu3
  -- scratch registers
  have hr0s : (rleRegs0S dw.stBid flush).lookup "scan" = some (.undef, rleBytePtrTyS) := rfl
  have hr0p : (rleRegs0S dw.stBid flush).lookup "prev" = some (.undef, .typedef "uInt" (.int .u32)) := rfl
  obtain ⟨vS, tS, _, hS1, hS2⟩ := hty "scan" (by decide)
  obtain ⟨vP, tP, _, hP1, hP2⟩ := hty "prev" (by decide)
  rw [hr0, hr0s] at hS2; rw [hr0, hr0p] at hP2
  simp only [Option.some.injEq, Prod.mk.injEq] at hS2 hP2
  obtain ⟨_, rfl⟩ := hS2; obtain ⟨_, rfl⟩ := hP2
  dsimp only at hS1 hP1
  have hr0e : (rleRegs0S dw.stBid flush).lookup "strend" = some (.undef, rleBytePtrTyS) := rfl
  obtain ⟨vE, tE, _, hE1, hE2⟩ := hty "strend" (by decide)
  rw [hr0, hr0e] at hE2
  simp only [Option.some.injEq, Prod.mk.injEq] at hE2
  obtain ⟨_, rfl⟩ := hE2
  dsimp only at hE1
  obtain ⟨sblk0, hsb0, _⟩ := hinv.1.2.1
  have hrfA : ∀ fld, fld ≠ "match_length" →
      readField? prog.tags ma (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hfne
    refine hbm.readField?_unchanged hok hcs hsb0 (fun fd hmem hname j hj hP => ?_)
    subst hname
    have := List.all_eq_true.mp ml_untouched_bl fd hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (h1 | h1) | h1
    · exact hfne h1
    · omega
    · omega
  have hwinA := (hrfA "window" (by decide)).trans w10
  have hssA : readNatField? prog.tags ma (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
    unfold readNatField? at q5 ⊢; rw [hrfA _ (by decide)]; exact q5
  obtain ⟨hss32, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hssA
  have hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hSr := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (rlScanP dw.winBid (ssS - 1)) hS1
  have hPr := (RegEnv.lookup_set_ne r (rlScanP dw.winBid (ssS - 1)) rleBytePtrTyS (show "scan" ≠ "prev" by decide)).trans hP1
  have hR0p := RegEnv.lookup_set_eq (nty := (.typedef "uInt" (.int .u32))) (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) hPr
  have hR0s := (RegEnv.lookup_set_ne _ (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) (.typedef "uInt" (.int .u32)) (show "prev" ≠ "scan" by decide)).trans hSr
  have hR1s := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (rlScanP dw.winBid (ssS - 1 + 1)) hR0s
  have hR2s := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (rlScanP dw.winBid (ssS - 1 + 1 + 1)) hR1s
  have hR3s := RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (rlScanP dw.winBid (ssS - 1 + 1 + 1 + 1)) hR2s
  have hR1p := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1)) rleBytePtrTyS (show "scan" ≠ "prev" by decide)).trans hR0p
  have hR2p := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "prev" by decide)).trans hR1p
  have hR3p := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "prev" by decide)).trans hR2p
  have hSre := (RegEnv.lookup_set_ne r (rlScanP dw.winBid (ssS - 1)) rleBytePtrTyS (show "scan" ≠ "strend" by decide)).trans hE1
  have hR0e := (RegEnv.lookup_set_ne _ (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) (.typedef "uInt" (.int .u32)) (show "prev" ≠ "strend" by decide)).trans hSre
  have hR1e := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1)) rleBytePtrTyS (show "scan" ≠ "strend" by decide)).trans hR0e
  have hR2e := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "strend" by decide)).trans hR1e
  have hR3e := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "strend" by decide)).trans hR2e
  have hSrs := (RegEnv.lookup_set_ne r (rlScanP dw.winBid (ssS - 1)) rleBytePtrTyS (show "scan" ≠ "s" by decide)).trans hs_r
  have hR0ss := (RegEnv.lookup_set_ne _ (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u8 v0))) (.typedef "uInt" (.int .u32)) (show "prev" ≠ "s" by decide)).trans hSrs
  have hR1ss := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1)) rleBytePtrTyS (show "scan" ≠ "s" by decide)).trans hR0ss
  have hR2ss := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "s" by decide)).trans hR1ss
  have hR3ss := (RegEnv.lookup_set_ne _ (rlScanP dw.winBid (ssS - 1 + 1 + 1 + 1)) rleBytePtrTyS (show "scan" ≠ "s" by decide)).trans hR2ss
  rw [rleRunThen_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
    vcExprDiscard_assign_var_mk, hR3e, vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hR3ss (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hwinA ?_
  refine vcExprR_arrow_readField?_schema hok hR3ss (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  rw [show (Val.ptr dw.winBid 0) = Val.ptr dw.winBid (Int64.ofNat 0) from rfl]
  refine rl_vcBinary_ptrAdd (o := 0) (d := ssS) (o' := ssS) hwbA (Nat.zero_le _)
    (by show ((BitVec.ofNat 32 ssS).toNat : Int) = ssS; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss32])
    (by omega) (by omega) (by simp) ?_
  rw [vcExprR_lit_mk]
  refine rl_vcBinary_ptrAdd (o := ssS) (d := 258) (o' := ssS + 258) hwbA (by omega) (by decide)
    (by omega) (by omega) (by omega) ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  try dsimp only
  first
  | rw [hR3e, vcDiscardAssignStepCont_some]
  | (simp only [rleBytePtrTyS] at hR3e; rw [hR3e, vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure (rv := .ptr dw.winBid (Int64.ofNat (ssS + 258)))
    (by simp [vcPureCast?, rleBytePtrTyS, CTy.unqual, CTy.isVoid, CTy.intKind?]) ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  try dsimp only
  have hR4p := (RegEnv.lookup_set_ne _ (Val.ptr dw.winBid (Int64.ofNat (ssS + 258))) rleBytePtrTyS
    (show "strend" ≠ "prev" by decide)).trans hR3p
  have hR4s := ((RegEnv.lookup_set_ne _ (Val.ptr dw.winBid (Int64.ofNat (ssS + 258))) rleBytePtrTyS
    (show "strend" ≠ "scan" by decide)).trans hR3s).trans
    (congrArg (fun k => some (Val.ptr dw.winBid (Int64.ofNat k), rleBytePtrTyS))
      (show ssS - 1 + 1 + 1 + 1 = ssS + 2 by omega))
  have hR4e := (RegEnv.lookup_set_eq (nty := rleBytePtrTyS) (Val.ptr dw.winBid (Int64.ofNat (ssS + 258))) hR3e).trans
    (congrArg (fun k => some (Val.ptr dw.winBid (Int64.ofNat k), rleBytePtrTyS))
      (show ssS + 258 = ssS + 2 + 256 by omega))
  rw [vcStmtListGen_cons_mk]
  refine rl_inner_doWhile (a := ssS + 2) (lim := hwS) hR4p hR4s hR4e hwbA (by omega) (fun j hj => wbytes j hj)
    (by omega) (fun i h1 h2 => ?_)
  try dsimp only
  refine hP _ s0 r m ma os n look ssS i dw.stBid dw.winBid flush v0 hl1 hl2 hr0 hs0 hmid hbm hrd hlk h3 hss h0 hwin
    h1 h2 (fun s2 a b c => ?_)
  show K.normal (s2.exitBlock _ 0)
  rw [SymState.exitBlock_self_bl s2 (by rw [a]; simp) b]
  exact hN s2 a b c

/-- `deflate_rle` with the finished callees and the concrete run-loop annotation; remaining: the
`match_length` computation / clamp after the run loop, and the match arm. -/
noncomputable def deflateRleSpec_closedAll6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hP : RleRunPostVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hM : RleMatchArmVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) rleScanInv rleScanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closedAll5 h userExt hHdrSmall rleScanInv rleScanMeas
    (rleRunVC_of h userExt _ _ _ _ hP) hM

end Zlib.Proof
