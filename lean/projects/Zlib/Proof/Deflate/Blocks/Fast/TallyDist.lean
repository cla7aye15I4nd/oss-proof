import Zlib.Proof.Deflate.Blocks.Rle.TallyDist2
import Zlib.Proof.Deflate.Blocks.Fast.Short

/-!
# `deflate_fast`: the inline `_tr_tally_dist(s, strstart - match_start, match_length - MIN_MATCH, bflush)`
(`Zlib.Proof.DeflateBlocksFastTallyDist`)

General distance `d = strstart - match_start ∈ [1, 32768]` (generalizes `rle_tally_dist_vc` /
`rle_tally_dist_tail_vc`, which handle `d = 1`), both branches of `d_code`, from explicit memory facts.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def fdDistInit : CExpr :=
  .cast (.typedef "ush" (.int .u16))
    (.paren (.paren (.binary .sub ((CExpr.var "s").arrow "strstart") ((CExpr.var "s").arrow "match_start"))))

def fdDistDecl : VarDecl := { name := "dist", ty := .typedef "ush" (.int .u16), init? := some (.expr fdDistInit) }

def fastTallyDistBlk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastECT prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: b :: _) => b
  | _ => .nop

theorem fastTallyDistBlk_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastTallyDistBlk prog gEnv m0 os0 insInv insMeas =
      .block [.decl rlLenDecl, .decl fdDistDecl,
        rlSymPush (.cast (.typedef "uch" (.int .u8)) (.var "dist")),
        rlSymPush (.cast (.typedef "uch" (.int .u8)) (.paren (.binary .shr (.var "dist") (.lit 8)))),
        rlSymPush (.var "len"),
        .expr (.incDec .postDec (.var "dist")),
        rlLtreeInc, rlDtreeInc, rlBflushStmt] := rfl

theorem fd_val32 {a : Nat} (ha : a < 2 ^ 32) : valIntNum IntKind.u32 (BitVec.ofNat 32 a) = (a : Int) := by
  show ((BitVec.ofNat 32 a).toNat : Int) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem fd_val16 {a : Nat} (ha : a < 65536) : valIntNum IntKind.u16 (BitVec.ofNat 16 a) = (a : Int) := by
  show ((BitVec.ofNat 16 a).toNat : Int) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem fd_vi32 {n : Nat} (hn : n < 2 ^ 31) : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (n : Int)) = n :=
  bv32_ti_ofNat hn

theorem fd_dist_val {ss ms : Nat} (hss : ss < 2 ^ 32) (hms : ms ≤ ss) (hd : ss - ms < 65536) :
    BitVec.ofInt IntKind.u16.bits (valIntNum IntKind.u16 (BitVec.ofInt IntKind.u16.bits
      (valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits ss)) -
        BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits ms)))))) =
      BitVec.ofNat 16 (ss - ms) := by
  erw [fd_val32 hss, fd_val32 (by omega : ms < 2 ^ 32)]
  erw [bv32_ofInt_sub_rl]
  rw [show (ss : Int) - ms = ((ss - ms : Nat) : Int) by omega]
  have e3 : valIntNum IntKind.u32 (BitVec.ofInt 32 ((ss - ms : Nat) : Int)) = ((ss - ms : Nat) : Int) := by
    show ((BitVec.ofInt 32 ((ss - ms : Nat) : Int)).toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  erw [e3]
  have e4 : valIntNum IntKind.u16 (BitVec.ofInt IntKind.u16.bits ((ss - ms : Nat) : Int)) = ((ss - ms : Nat) : Int) := by
    show ((BitVec.ofInt 16 ((ss - ms : Nat) : Int)).toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  rw [e4]; exact BitVec.ofInt_natCast _ _

theorem fd_u8_of_u16 {d : Nat} (hd : d < 65536) :
    BitVec.ofInt IntKind.u8.bits (valIntNum IntKind.u16 (BitVec.ofNat 16 d)) = BitVec.ofNat 8 (d % 256) := by
  rw [fd_val16 hd]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofInt 8 (d : Int)).toNat = (BitVec.ofNat 8 (d % 256)).toNat
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem fd_shrK {d k : Nat} (hd : d < 65536) :
    (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.u16 (BitVec.ofNat 16 d))).sshiftRight k =
      BitVec.ofNat 32 (d / 2 ^ k) ∧ (d / 2 ^ k) < 2 ^ 31 := by
  rw [fd_val16 hd]
  have hy : (BitVec.ofInt 32 (d : Int)).toNat = d := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmy : (BitVec.ofInt 32 (d : Int)).msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [hy]; omega)
  have hle : d / 2 ^ k ≤ d := Nat.div_le_self _ _
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofInt 32 (d : Int)).sshiftRight k).toNat = (BitVec.ofNat 32 (d / 2 ^ k)).toNat
  rw [BitVec.toNat_sshiftRight_of_msb_false hmy, hy, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem fd_shr8 {d : Nat} (hd : d < 65536) :
    BitVec.ofInt IntKind.u8.bits (valIntNum IntKind.i32 ((BitVec.ofInt IntKind.i32.bits
      (valIntNum IntKind.u16 (BitVec.ofNat 16 d))).sshiftRight
        (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 8)).toNat)) = BitVec.ofNat 8 (d / 256) := by
  have e8 : (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 8)).toNat = 8 := by decide
  rw [e8]
  obtain ⟨e, hlt⟩ := fd_shrK (k := 8) hd
  rw [e]
  have hti : valIntNum IntKind.i32 (BitVec.ofNat 32 (d / 2 ^ 8)) = ((d / 2 ^ 8 : Nat) : Int) := by
    have := fd_vi32 hlt; rw [BitVec.ofInt_natCast] at this; exact this
  rw [hti, show (2 : Nat) ^ 8 = 256 from rfl]; exact BitVec.ofInt_natCast _ _

theorem fd_rhs1 {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {gEnv : Env}
    {rD : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mh : List (BlockId × Int64 × Nat)} {d : Nat}
    (hd : d < 65536)
    (hd_l : RegEnv.lookup rD "dist" = some (.int .u16 (BitVec.ofNat 16 d), CTy.typedef "ush" (CTy.int IntKind.u16))) :
    vcExprR prog cfg contracts gEnv { regs := rD, stack := stk, mem := m, os := os } [] mh
      (.cast (.typedef "uch" (.int .u8)) (.var "dist"))
      fun rv _ s3 mv3 mh3 =>
        s3 = { regs := rD, stack := stk, mem := m, os := os } ∧ mv3 = [] ∧ mh3 = mh ∧
          rv = .int .u8 (BitVec.ofNat 8 (d % 256)) := by
  rw [vcExprR_cast_mk]
  refine vcR_var_gen_bl hd_l rfl List.not_mem_nil Val.noConfusion ?_
  refine vcCast_int_pure (k2 := .u8) rfl ⟨rfl, rfl, rfl, ?_⟩
  rw [fd_u8_of_u16 hd]

theorem fd_rhs2 {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {gEnv : Env}
    {rD : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mh : List (BlockId × Int64 × Nat)} {d : Nat}
    (hd : d < 65536)
    (hd_l : RegEnv.lookup rD "dist" = some (.int .u16 (BitVec.ofNat 16 d), CTy.typedef "ush" (CTy.int IntKind.u16))) :
    vcExprR prog cfg contracts gEnv { regs := rD, stack := stk, mem := m, os := os } [] mh
      (.cast (.typedef "uch" (.int .u8)) (.paren (.binary .shr (.var "dist") (.lit 8))))
      fun rv _ s3 mv3 mh3 =>
        s3 = { regs := rD, stack := stk, mem := m, os := os } ∧ mv3 = [] ∧ mh3 = mh ∧
          rv = .int .u8 (BitVec.ofNat 8 (d / 256)) := by
  rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcR_var_gen_bl hd_l rfl List.not_mem_nil Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.u16.promote = .i32 from rfl]
  simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
  refine ⟨by first | decide | exact ⟨by decide, by decide⟩, ?_⟩
  refine vcCast_int_pure (k2 := .u8) rfl ⟨by first | trivial | rfl, by first | trivial | rfl,
    by first | trivial | rfl, ?_⟩
  rw [fd_shr8 hd]

theorem fd_dist_dec {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {gEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {d : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hd1 : 1 ≤ d) (hd : d < 65536)
    (hl : r.lookup "dist" = some (.int .u16 (BitVec.ofNat 16 d), CTy.typedef "ush" (CTy.int IntKind.u16)))
    (hk : K (SymState.mk (RegEnv.set r "dist" (.int .u16 (BitVec.ofNat 16 (d - 1))) (CTy.typedef "ush" (CTy.int IntKind.u16)))
      stk m os) ["dist"] []) :
    vcExprDiscard prog cfg contracts gEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.incDec .postDec (.var "dist")) K := by
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk, hl, vcIncDecVarCont_some]
  refine ⟨List.not_mem_nil, Val.noConfusion, rfl, ?_⟩
  refine vcBin_i32_arith (a := (d : Int)) (b := -1) (res := ((d - 1 : Nat) : Int)) (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
    (fd_val16 hd) (by decide) (by omega) (by decide) (by omega) ?_
  refine vcCast_int_pure (k2 := .u16) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  have e : BitVec.ofInt IntKind.u16.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits ((d - 1 : Nat) : Int))) =
      BitVec.ofNat 16 (d - 1) := by
    rw [fd_vi32 (by omega)]; exact BitVec.ofInt_natCast _ _
  rw [e]; exact hk

/-- `vcBinary` of `(u16 dist) >> 7` (the `d_code` high branch). -/
theorem fd_shr7_vc {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {d : Nat} {K : Val → CTy → Prop}
    (hd : d < 65536)
    (hk : K (.int .i32 (BitVec.ofNat 32 (d / 128))) (.int .i32)) :
    vcBinary cfg tags m .shr (.int .u16 (BitVec.ofNat 16 d)) (CTy.int IntKind.u16)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 7)) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.u16.promote = .i32 from rfl]
  simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
  refine ⟨by first | decide | exact ⟨by decide, by decide⟩, ?_⟩
  have e7 : (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 7)).toNat = 7 := by decide
  rw [e7, (fd_shrK (k := 7) hd).1]
  exact hk

/-- `d_code(dist)` for `dist = dm1 ≤ 32767` held in an `ush` register. -/
theorem fd_dcode {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {r : RegEnv} {m : Mem} {os : OSState} {dm1 : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hl : r.lookup "dist" = some (.int .u16 (BitVec.ofNat 16 dm1), CTy.typedef "ush" (CTy.int IntKind.u16)))
    (hdc_none : r.lookup "_dist_code" = none) (hdm1 : dm1 ≤ 32767)
    (hk : ∀ bv : BitVec 8, bv.toNat < 30 →
      bv = BitVec.ofInt 8 Zlib.Tables.treesH_vals__dist_code[if dm1 < 256 then dm1 else 256 + dm1 / 128]! →
      K (.int .u8 bv) (.int .u8) { regs := r, stack := [], mem := m, os := os } [] []) :
    vcExprR prog cfg contracts gEnv { regs := r, stack := [], mem := m, os := os } [] []
      (.paren (.cond (.binary .lt (.paren (.var "dist")) (.lit 256))
        (.index (.var "_dist_code") (.var "dist"))
        (.index (.var "_dist_code") (.binary .add (.lit 256) (.paren (.binary .shr (.paren (.var "dist")) (.lit 7))))))) K := by
  obtain ⟨b_dc, blk_dc, hlu_dc, hm0_dc, hro_dc, _, hsz_dc, _, _, hrd_dc⟩ := h._dist_code_prop
  have hm_dc : m.blocks b_dc = some blk_dc := libGlobals_ro_block_eq h hlib hm0_dc hro_dc
  have hsz_el : sizeofTy prog.tags (CTy.const_ (.typedef "uch" (.int .u8))) = 1 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk, vcExprR_paren_mk]
  refine vcR_var hl rfl Val.noConfusion ?_
  rw [vcExprR_lit_mk]; unfold vcBinary vcIntBinOp
  dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.u16.usualArith IntKind.i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [fd_val16 (by omega), fd_vi32 (by omega),
    show valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 256))) =
      ((256 : Nat) : Int) from by decide]
  refine vcBranch_ite_fb (fun hc => ?_) (fun hc => ?_)
  · have hlt : dm1 < 256 := by unfold Sem.cmpOrd at hc; simp at hc; omega
    obtain ⟨bv, hrv0, hbv, hlt30⟩ := hrd_dc dm1 (by omega)
    refine vcExprR_arr_elem (baseOff := 0) (idx := dm1) (el := CTy.const_ (.typedef "uch" (.int .u8))) (elemSz := 1)
      rfl hsz_el (by decide) hm_dc (by omega) (by omega)
      (vcExprR_var_global_array hdc_none rfl hlu_dc ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var hl rfl Val.noConfusion ⟨rfl, rfl, rfl, .u16, _, rfl, fd_val16 (by omega)⟩)
      (by rw [Nat.zero_add, Nat.one_mul, readVal_eq_of_blocks_eq prog.tags (hm_dc.trans hm0_dc.symm)]; exact hrv0) ?_
    exact hk bv hlt30 (by simp only [hlt, ↓reduceIte]; exact hbv)
  · have hge : ¬ dm1 < 256 := by unfold Sem.cmpOrd at hc; simp at hc; omega
    obtain ⟨bv, hrv0, hbv, hlt30⟩ := hrd_dc (256 + dm1 / 128) (by omega)
    refine vcExprR_arr_elem (baseOff := 0) (idx := 256 + dm1 / 128) (el := CTy.const_ (.typedef "uch" (.int .u8)))
      (elemSz := 1) rfl hsz_el (by decide) hm_dc (by omega) (by omega)
      (vcExprR_var_global_array hdc_none rfl hlu_dc ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
      (by rw [Nat.zero_add, Nat.one_mul, readVal_eq_of_blocks_eq prog.tags (hm_dc.trans hm0_dc.symm)]; exact hrv0) ?_
    · rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk]
      refine vcR_var hl rfl Val.noConfusion ?_
      rw [vcExprR_lit_mk]
      dsimp only [Sem.ofIntCast, CTy.decay]
      refine fd_shr7_vc (d := dm1) (by omega) ?_
      refine vcBin_i32_arith (a := 256) (b := ((dm1 / 128 : Nat) : Int)) (res := ((256 + dm1 / 128 : Nat) : Int))
        (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl (by decide)
        (by have := fd_vi32 (n := dm1 / 128) (by omega); rw [BitVec.ofInt_natCast] at this; exact this)
        (by decide) (by omega) (by omega) ?_
      exact ⟨rfl, rfl, rfl, .i32, _, rfl, fd_vi32 (by omega)⟩
    · exact hk bv hlt30 (by simp only [hge, ↓reduceIte]; exact hbv)

/-- `d_code` table index for `dist - 1 = k`. -/
def fdDIdx (k : Nat) : Nat := if k < 256 then k else 256 + k / 128

/-- The `dyn_dtree` slot bumped for distance `d`. -/
def fdDCode (d : Nat) : Nat := (BitVec.ofInt 8 Zlib.Tables.treesH_vals__dist_code[fdDIdx (d - 1)]!).toNat

theorem fdDCode_lt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {d : Nat} (hd1 : 1 ≤ d) (hd : d ≤ 32768) : fdDCode d < 30 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hrd_dc⟩ := h._dist_code_prop
  obtain ⟨bv, _, hbv, hlt⟩ := hrd_dc (fdDIdx (d - 1)) (by unfold fdDIdx; split <;> omega)
  unfold fdDCode; rw [← hbv]; exact hlt

/-- `dist--`, the `_length_code` and `d_code` frequency bumps (after the three `sym_buf` pushes). -/
theorem fast_tally_dist_tail_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {Kb : ContPost}
    {r : RegEnv} {m3 : Mem} {os : OSState} {stBid : BlockId} {sblk : Machine.Block} {ml d oldL oldD : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m3 os)
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hdc_none : r.lookup "_dist_code" = none) (hlc_none : r.lookup "_length_code" = none)
    (hsb : m3.blocks stBid = some sblk) (hk0 : sblk.kind = .heap) (hrw : sblk.perm = .rw) (hsz : 5968 ≤ sblk.size)
    (hba : sblk.baseAddr.toNat % 8 = 0) (h3 : 3 ≤ ml) (h258 : ml ≤ 258) (hd1 : 1 ≤ d) (hd : d ≤ 32768)
    (hrdL : Sem.readVal prog.tags m3 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldL))) (hL : oldL + 1 < 65536)
    (hrdD : Sem.readVal prog.tags m3 stBid (Int64.ofNat (2504 + 4 * fdDCode d + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD))) (hD : oldD + 1 < 65536)
    (hres : ∀ m5, BlkMut m3 m5 stBid
        (fun i => (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
          (2504 + 4 * fdDCode d ≤ i ∧ i < 2504 + 4 * fdDCode d + 2)) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat (2504 + 4 * fdDCode d + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy Kb
        { regs := ("dist", .int .u16 (BitVec.ofNat 16 (d - 1)), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
            ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r,
          stack := [], mem := m5, os := os } [rlBflushStmt]) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy Kb
      { regs := ("dist", .int .u16 (BitVec.ofNat 16 d), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
          ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r,
        stack := [], mem := m3, os := os }
      [.expr (.incDec .postDec (.var "dist")), rlLtreeInc, rlDtreeInc, rlBflushStmt] := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine fd_dist_dec hd1 (by omega) (by simp only [RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]) ?_
  have hset : RegEnv.set (("dist", .int .u16 (BitVec.ofNat 16 d), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
      ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "dist"
      (.int .u16 (BitVec.ofNat 16 (d - 1))) (CTy.typedef "ush" (CTy.int IntKind.u16)) =
      ("dist", .int .u16 (BitVec.ofNat 16 (d - 1)), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
        ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r := by
    simp [RegEnv.set_cons]
  rw [hset]
  let rD : RegEnv := ("dist", .int .u16 (BitVec.ofNat 16 (d - 1)), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
    ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r
  have hs_rD : RegEnv.lookup rD "s" = some (.ptr stBid 0, huffSPtrTy) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hd_l : RegEnv.lookup rD "dist" =
      some (.int .u16 (BitVec.ofNat 16 (d - 1)), CTy.typedef "ush" (CTy.int IntKind.u16)) := by
    simp only [rD, RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  have hl_l : RegEnv.lookup rD "len" = some (.int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true]
  have hdc_rD : RegEnv.lookup rD "_dist_code" = none := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hdc_none
  have hlc_rD : RegEnv.lookup rD "_length_code" = none := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hlc_none
  show vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy Kb
    { regs := rD, stack := [], mem := m3, os := os } [rlLtreeInc, rlDtreeInc, rlBflushStmt]
  -- `s->dyn_ltree[_length_code[len] + LITERALS + 1].Freq++`
  rw [vcStmtListGen_cons_mk]; unfold rlLtreeInc; rw [vcStmtGen_expr_mk]
  obtain ⟨b_lc, blk_lc, hlu_lc, hm0_lc, hro_lc, _, hsz_lc, _, _, hrd_lc⟩ := h._length_code_prop
  have hm3_lc : m3.blocks b_lc = some blk_lc := libGlobals_ro_block_eq h hlib hm0_lc hro_lc
  obtain ⟨bv_lc, hrv_lc0, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hlidx : rlLIdx ml = bv_lc.toNat + 257 := by unfold rlLIdx; rw [hbv_lc_eq]
  have hlidx_lt : rlLIdx ml < 286 := by omega
  have hdc_lt : fdDCode d < 30 := fdDCode_lt h hd1 hd
  refine vcD_ctData_inc_u16 (baseOff := 212) (idx := rlLIdx ml) (foff := 0) (oldV := oldL)
    h.prog_tags_eq rfl hsz_ct hsb hrw (by omega) (by decide) (by omega) (by omega)
    (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) hL
    (vcExprR_arrow_array h.prog_tags_eq hs_rD hsb fd_dyn_ltree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by
      have hsz_u8 : sizeofTy prog.tags (CTy.const_ (.typedef "uch" (.int .u8))) = 1 := by
        rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
      rw [vcExprR_binary_mk, vcExprR_binary_mk]
      refine vcExprR_arr_elem (baseOff := 0) (idx := ml - 3) (el := CTy.const_ (.typedef "uch" (.int .u8)))
        (elemSz := 1) rfl hsz_u8 (by decide)
        hm3_lc (by omega) (by omega) (vcExprR_var_global_array hlc_rD rfl hlu_lc ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var hl_l rfl Val.noConfusion ⟨rfl, rfl, rfl, .u8, _, rfl, by
          show ((BitVec.ofNat 8 (ml - 3)).toNat : Int) = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩)
        (by rw [Nat.zero_add, Nat.one_mul, readVal_eq_of_blocks_eq prog.tags (hm3_lc.trans hm0_lc.symm)]; exact hrv_lc0) ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := (bv_lc.toNat : Int)) (b := 256) (res := ((bv_lc.toNat + 256 : Nat) : Int))
        (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
        (by simp [valIntNum, show IntKind.u8.signed = false from rfl])
        rfl (by omega) (by decide) (by omega) ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := ((bv_lc.toNat + 256 : Nat) : Int)) (b := 1) (res := (rlLIdx ml : Int))
        (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
        (by dsimp only [valIntNum, IntKind.signed]; exact bv32_ti_ofNat (n := bv_lc.toNat + 256) (by omega))
        rfl (by omega) (by decide) (by omega) ?_
      exact ⟨rfl, rfl, rfl, .i32, _, rfl, by
        dsimp only [IntKind.signed]; exact bv32_ti_ofNat (n := rlLIdx ml) (by omega)⟩)
    hrdL (fun m4 hbm34 hrd4 => ?_)
  dsimp only at hbm34 ⊢
  -- `s->dyn_dtree[d_code(dist)].Freq++`
  rw [vcStmtListGen_cons_mk]; unfold rlDtreeInc; rw [vcStmtGen_expr_mk]
  obtain ⟨sblk4, hsb4, hms4, _⟩ := hbm34.blkRel sblk hsb
  have hlib4 := hbm34.libGlobalsOk hsb hk0 hlib
  have hrdD4 : Sem.readVal prog.tags m4 stBid (Int64.ofNat (2504 + 4 * fdDCode d + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD)) := by
    rw [hbm34.readVal_nat_unchanged hsb (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hrdD
  refine vcD_ctData_inc_u16 (baseOff := 2504) (idx := fdDCode d) (foff := 0) (oldV := oldD)
    h.prog_tags_eq rfl hsz_ct hsb4 (hms4.2.2.1.trans hrw) (by rw [hms4.2.2.2.2]; omega) (by decide)
    (by rw [hms4.1]; omega) (by omega) (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) hD
    (vcExprR_arrow_array h.prog_tags_eq hs_rD hsb4 fd_dyn_dtree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fd_dcode h hlib4 hd_l hdc_rD (by omega) (fun bv _ hbv => ⟨rfl, rfl, rfl, .u8, _, rfl, by
      show ((bv.toNat : Nat) : Int) = ((fdDCode d : Nat) : Int)
      unfold fdDCode fdDIdx; rw [← hbv]⟩))
    hrdD4 (fun m5 hbm45 hrd5 => ?_)
  dsimp only at hbm45 ⊢
  refine hres m5 ((hbm34.trans hbm45).mono (fun i hi => by
    rcases hi with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩)) ?_ hrd5
  rw [hbm45.readVal_nat_unchanged hsb4 (by omega) (fun j hj => by
    rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
  exact hrd4

/-- The `ush len`, `ush dist` declarations and the three `sym_buf` pushes of the fast
`_tr_tally_dist`, from explicit memory facts. -/
theorem fast_tally_dist_head_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid pbufBid : BlockId} {sblk pblk : Machine.Block}
    {ml ss ms sn litBuf : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (r_ml : readField? prog.tags m (.ptr stBid 0) "internal_state" "match_length" =
      some (.int .u32 (BitVec.ofNat 32 ml))) (h3 : 3 ≤ ml) (h258 : ml ≤ 258)
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_ms : readField? prog.tags m (.ptr stBid 0) "internal_state" "match_start" =
      some (.int .u32 (BitVec.ofNat 32 ms)))
    (hss32 : ss < 2 ^ 32) (hms1 : ms + 1 ≤ ss) (hd : ss - ms ≤ 32768)
    (hne : stBid ≠ pbufBid)
    (hsb : m.blocks stBid = some sblk) (hrw : sblk.perm = .rw) (hsz : 5968 ≤ sblk.size)
    (hba : sblk.baseAddr.toNat % 8 = 0)
    (hpb : m.blocks pbufBid = some pblk) (hprw : pblk.perm = .rw) (hpsz : litBuf + sn + 3 ≤ pblk.size)
    (hlim : litBuf + sn + 3 < 2 ^ 63) (hsn32 : sn + 3 < 2 ^ 32)
    (hsymBuf : Sem.readVal prog.tags m stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)))
    (hsn : Sem.readVal prog.tags m stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)))
    (hrest : ∀ (m3 : Mem) (pblk3 : Machine.Block),
      TwoBlkMut m m3 stBid pbufBid (fun i => 5900 ≤ i ∧ i < 5904)
        (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
      Sem.readVal prog.tags m3 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
      m3.blocks pbufBid = some pblk3 →
      pblk3.bytes (litBuf + sn) = .byte (UInt8.ofNat ((ss - ms) % 256)) →
      pblk3.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat ((ss - ms) / 256)) →
      pblk3.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3)) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy
        { normal := fun s' => K.normal (s'.exitBlock r.length 0),
          onBreak := fun s' => K.onBreak (s'.exitBlock r.length 0),
          onContinue := fun s' => K.onContinue (s'.exitBlock r.length 0), onReturn := K.onReturn,
          onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length 0) }
        { regs := ("dist", .int .u16 (BitVec.ofNat 16 (ss - ms)), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
            ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r,
          stack := [], mem := m3, os := os }
        [.expr (.incDec .postDec (.var "dist")), rlLtreeInc, rlDtreeInc, rlBflushStmt]) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } (fastTallyDistBlk prog gEnv m0 os0 insInv insMeas) := by
  have hok := internalStateLayoutOK_of_init h
  rw [fastTallyDistBlk_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold rlLenDecl rlLenInit
  rw [vcDeclList_reg_expr_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ml ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  have hsz1 : max 1 (sizeofTy prog.tags (CTy.typedef "uch" (CTy.int IntKind.u8))) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int, ptrDiffLimit_val]; decide
  have hal1 : 0 < max 1 (alignofTy prog.tags (CTy.typedef "uch" (CTy.int IntKind.u8))) := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide
  refine vcCast_int_pure (k2 := .u8) rfl ?_
  refine vcCast_int_pure (k2 := .u8) rfl ⟨hsz1, hal1, rfl, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  erw [rl_lenv h3 h258]
  -- `ush dist = (ush)(strstart - match_start)`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold fdDistDecl fdDistInit
  rw [vcDeclList_reg_expr_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ms ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  have hsz2 : max 1 (sizeofTy prog.tags (CTy.typedef "ush" (CTy.int IntKind.u16))) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int, ptrDiffLimit_val]; decide
  have hal2 : 0 < max 1 (alignofTy prog.tags (CTy.typedef "ush" (CTy.int IntKind.u16))) := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide
  refine vcCast_int_pure (k2 := .u16) rfl ?_
  refine vcCast_int_pure (k2 := .u16) rfl ⟨hsz2, hal2, rfl, ⟨_, rfl⟩, fun v1 hv1 => ?_⟩
  subst hv1
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  erw [fd_dist_val hss32 (by omega) (by omega)]
  try dsimp only
  let rD : RegEnv := ("dist", .int .u16 (BitVec.ofNat 16 (ss - ms)), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
    ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r
  have hs_r' : RegEnv.lookup rD "s" = some (.ptr stBid 0, huffSPtrTy) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hd_l : RegEnv.lookup rD "dist" =
      some (.int .u16 (BitVec.ofNat 16 (ss - ms)), CTy.typedef "ush" (CTy.int IntKind.u16)) := by
    simp only [rD, RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  have hl_l : RegEnv.lookup rD "len" = some (.int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true]
  show vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy _ { regs := rD, stack := [], mem := m, os := os } _
  -- push 1: `(uch)dist`
  rw [vcStmtListGen_cons_mk]; unfold rlSymPush; rw [vcStmtGen_expr_mk]
  refine vcD_symBuf_push_byte_bl (u := BitVec.ofNat 8 ((ss - ms) % 256)) (k := .u8)
    (w := BitVec.ofNat 8 ((ss - ms) % 256))
    (by rw [show valIntNum IntKind.u8 (BitVec.ofNat 8 ((ss - ms) % 256)) =
        ((BitVec.ofNat 8 ((ss - ms) % 256)).toNat : Int) from rfl,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _) h.prog_tags_eq hne
    hs_r' hsb hrw hsz hba hpb hprw (by omega) (by omega) (by omega) hsymBuf hsn
    (fun _ => fd_rhs1 (by omega) hd_l)
    (fun m1 pblk1 htbm01 hsn_rd1 hp1 hb0_1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk1, hsb1, hms1, _⟩ := htbm01.blk1Rel sblk hsb
  obtain ⟨_, hp1_r, hmp1, _⟩ := htbm01.blk2Rel pblk hpb; rw [hp1, Option.some.injEq] at hp1_r; subst hp1_r
  have hsymBuf_rd1 : Sem.readVal prog.tags m1 stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm01.readVal1_unchanged hsb (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf
  refine vcD_symBuf_push_byte_bl (u := BitVec.ofNat 8 ((ss - ms) / 256)) (k := .u8)
    (w := BitVec.ofNat 8 ((ss - ms) / 256))
    (by rw [show valIntNum IntKind.u8 (BitVec.ofNat 8 ((ss - ms) / 256)) =
        ((BitVec.ofNat 8 ((ss - ms) / 256)).toNat : Int) from rfl,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _) h.prog_tags_eq hne hs_r'
    hsb1 (hms1.2.2.1.trans hrw) (hms1.1.symm ▸ hsz) (hms1.2.2.2.2.symm ▸ hba)
    hp1 (hmp1.2.2.1.trans hprw) (by rw [hmp1.1]; omega) (by omega) (by omega) hsymBuf_rd1 hsn_rd1
    (fun _ => fd_rhs2 (by omega) hd_l)
    (fun m2 pblk2 htbm12 hsn_rd2 hp2 hb1_2 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have htbm02 := htbm01.trans htbm12
  obtain ⟨sblk2, hsb2, hms2, _⟩ := htbm02.blk1Rel sblk hsb
  obtain ⟨_, hp2_r, hmp2, _⟩ := htbm02.blk2Rel pblk hpb; rw [hp2, Option.some.injEq] at hp2_r; subst hp2_r
  have hsymBuf_rd2 : Sem.readVal prog.tags m2 stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm02.readVal1_unchanged hsb (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf
  refine vcD_symBuf_push_byte_bl (u := BitVec.ofNat 8 (ml - 3)) (k := .u8) (w := BitVec.ofNat 8 (ml - 3))
    (by rw [show valIntNum IntKind.u8 (BitVec.ofNat 8 (ml - 3)) = ((BitVec.ofNat 8 (ml - 3)).toNat : Int) from rfl,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _) h.prog_tags_eq hne hs_r'
    hsb2 (hms2.2.2.1.trans hrw) (hms2.1.symm ▸ hsz) (hms2.2.2.2.2.symm ▸ hba)
    hp2 (hmp2.2.2.1.trans hprw) (by rw [hmp2.1]; omega) (by omega) (by omega) hsymBuf_rd2 hsn_rd2
    (fun _ => by
      dsimp only
      exact vcR_var_gen_bl hl_l rfl List.not_mem_nil Val.noConfusion ⟨rfl, rfl, rfl, rfl⟩)
    (fun m3 pblk3 htbm23 hsn_rd3 hp3 hb2_3 => ?_)
  dsimp only
  have htbm03 := htbm02.trans htbm23
  obtain ⟨_, hp3_2, _, hbp23⟩ := htbm23.blk2Rel pblk2 hp2; rw [hp3, Option.some.injEq] at hp3_2; subst hp3_2
  obtain ⟨_, hp2_1, _, hbp12⟩ := htbm12.blk2Rel pblk1 hp1; rw [hp2, Option.some.injEq] at hp2_1; subst hp2_1
  have e0 : (BitVec.ofNat 8 ((ss - ms) % 256)).toNat = (ss - ms) % 256 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e1 : (BitVec.ofNat 8 ((ss - ms) / 256)).toNat = (ss - ms) / 256 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 8 (ml - 3)).toNat = ml - 3 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine hrest m3 pblk3 (htbm03.mono ?_ ?_) hsn_rd3 hp3 ?_ ?_ ?_
  · rintro i ((h1 | h1) | h1) <;> exact ⟨by omega, by omega⟩
  · rintro i ((h1 | h1) | h1) <;> exact ⟨by omega, by omega⟩
  · rw [hbp23 _ (by omega), hbp12 _ (by omega), ← e0]; exact hb0_1
  · rw [show litBuf + sn + 1 = litBuf + (sn + 1) by omega, hbp23 _ (by omega), ← e1]; exact hb1_2
  · rw [show litBuf + sn + 2 = litBuf + (sn + 1 + 1) by omega, ← e2]; exact hb2_3

/-- The whole fast `_tr_tally_dist` block (except the final `bflush` statement, left in `hres`). -/
theorem fast_tally_dist_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid pbufBid : BlockId} {sblk pblk : Machine.Block}
    {ml ss ms sn litBuf oldL oldD : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hdc_none : r.lookup "_dist_code" = none) (hlc_none : r.lookup "_length_code" = none)
    (r_ml : readField? prog.tags m (.ptr stBid 0) "internal_state" "match_length" =
      some (.int .u32 (BitVec.ofNat 32 ml))) (h3 : 3 ≤ ml) (h258 : ml ≤ 258)
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_ms : readField? prog.tags m (.ptr stBid 0) "internal_state" "match_start" =
      some (.int .u32 (BitVec.ofNat 32 ms)))
    (hss32 : ss < 2 ^ 32) (hms1 : ms + 1 ≤ ss) (hd : ss - ms ≤ 32768)
    (hne : stBid ≠ pbufBid)
    (hsb : m.blocks stBid = some sblk) (hk0 : sblk.kind = .heap) (hrw : sblk.perm = .rw) (hsz : 5968 ≤ sblk.size)
    (hba : sblk.baseAddr.toNat % 8 = 0)
    (hpb : m.blocks pbufBid = some pblk) (hpk : pblk.kind = .heap) (hprw : pblk.perm = .rw)
    (hpsz : litBuf + sn + 3 ≤ pblk.size) (hlim : litBuf + sn + 3 < 2 ^ 63) (hsn32 : sn + 3 < 2 ^ 32)
    (hsymBuf : Sem.readVal prog.tags m stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)))
    (hsn : Sem.readVal prog.tags m stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)))
    (hrdL : Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldL))) (hL : oldL + 1 < 65536)
    (hrdD : Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * fdDCode (ss - ms) + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD))) (hD : oldD + 1 < 65536)
    (hres : ∀ (m5 : Mem) (pblk5 : Machine.Block),
      TwoBlkMut m m5 stBid pbufBid
        (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
          (2504 + 4 * fdDCode (ss - ms) ≤ i ∧ i < 2504 + 4 * fdDCode (ss - ms) + 2))
        (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
      Sem.readVal prog.tags m5 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat (2504 + 4 * fdDCode (ss - ms) + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) →
      m5.blocks pbufBid = some pblk5 →
      pblk5.bytes (litBuf + sn) = .byte (UInt8.ofNat ((ss - ms) % 256)) →
      pblk5.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat ((ss - ms) / 256)) →
      pblk5.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3)) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy
        { normal := fun s' => K.normal (s'.exitBlock r.length 0),
          onBreak := fun s' => K.onBreak (s'.exitBlock r.length 0),
          onContinue := fun s' => K.onContinue (s'.exitBlock r.length 0), onReturn := K.onReturn,
          onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length 0) }
        { regs := ("dist", .int .u16 (BitVec.ofNat 16 (ss - ms - 1)), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
            ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r,
          stack := [], mem := m5, os := os } [rlBflushStmt]) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } (fastTallyDistBlk prog gEnv m0 os0 insInv insMeas) := by
  have hdc_lt : fdDCode (ss - ms) < 30 := fdDCode_lt h (by omega) hd
  obtain ⟨b_lc, blk_lc, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
  obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
  have hlidx_lt : rlLIdx ml < 286 := by unfold rlLIdx; rw [← hbv_lc_eq]; omega
  refine fast_tally_dist_head_vc h hs_r r_ml h3 h258 r_ss r_ms hss32 hms1 hd hne hsb hrw hsz hba hpb hprw
    (by omega) (by omega) hsn32 hsymBuf hsn (fun m3 pblk3 htbm hsn3 hp3 hb0 hb1 hb2 => ?_)
  obtain ⟨sblk3, hsb3, hms3, _⟩ := htbm.blk1Rel sblk hsb
  have hlib3 := htbm.libGlobalsOk hsb hk0 hpb hpk hlib
  have hrd3 : ∀ off, off + 2 ≤ 5900 → Sem.readVal prog.tags m3 stBid (Int64.ofNat off) (.int .u16) =
      Sem.readVal prog.tags m stBid (Int64.ofNat off) (.int .u16) := fun off h1 =>
    htbm.readVal1_nat_unchanged hsb (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)
  refine fast_tally_dist_tail_vc h hlib3 hs_r hdc_none hlc_none hsb3 (hms3.2.2.2.1.trans hk0)
    (hms3.2.2.1.trans hrw) (by rw [hms3.1]; exact hsz) (by rw [hms3.2.2.2.2]; exact hba) h3 h258
    (by omega) hd ((hrd3 _ (by omega)).trans hrdL) hL ((hrd3 _ (by omega)).trans hrdD) hD
    (fun m5 hbm35 hrdL5 hrdD5 => ?_)
  have hp5 : m5.blocks pbufBid = some pblk3 := (hbm35.otherEq _ (Ne.symm hne)).trans hp3
  refine hres m5 pblk3 ((htbm.trans (TwoBlkMut.of_blkMut1 hne hbm35)).mono
      (fun i hi => by rcases hi with hi | hi | hi <;> omega)
      (fun i hi => by rcases hi with hi | hi; exact hi; exact hi.elim)) ?_ hrdL5 hrdD5 hp5 hb0 hb1 hb2
  rw [hbm35.readVal_unchanged hsb3 (fun j hj => by
    rw [sizeofTy_int] at hj; rw [show (5900 : Int64).toInt.toNat = 5900 from rfl]
    dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
  exact hsn3

end Zlib.Proof
