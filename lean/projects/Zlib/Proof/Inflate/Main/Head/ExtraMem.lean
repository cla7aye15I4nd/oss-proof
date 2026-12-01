import Zlib.Proof.Inflate.Main.Table
import Zlib.Proof.Inflate.Main.Head.ExtraCrc
import Zlib.Proof.Inflate.Main.Head.ExlenNull
import Zlib.Proof.Deflate.WinHelpers
import Zlib.Proof.Inffast.CopyBack
import Zlib.Proof.Infback.Modes.Table.Table18

/-!
# `Zlib.Proof.InflateMainHeadExtraMem` — the `zmemcpy` into `head->extra` of `case EXTRA:`

`if (state->head != Z_NULL && state->head->extra != Z_NULL &&
    state->length <= state->was &&
    (len = state->was - state->length) < state->head->extra_max)
  zmemcpy(state->head->extra + len, next,
          copy > state->head->extra_max - len ? state->head->extra_max - len : copy);`

The offset comes from the saved length of this stream. The copy uses only the space
remaining in the caller’s extra-field buffer.
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy u8ConstPtrTy)

set_option maxRecDepth 200000

/-- libc `memcpy` as these proofs need it in the contract environment (what
`contractsFor_lookup` gives for `IfCtx.contracts`). -/
noncomputable def ifMemcpySpec (ctx : IfCtx) :=
  (memcpySpec (cfg := zlibPointerConfig) ctx.h.prog_fns_memcpy (zlibExt_memcpy_iff ctx.userExt)).toSafeSpec

def IfMemcpyContract (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∃ cm, contracts "memcpy" = some cm ∧
    cm.sym = (ifMemcpySpec ctx).sym ∧ cm.retTy = (ifMemcpySpec ctx).retTy ∧
    cm.paramTys = (ifMemcpySpec ctx).paramTys ∧ cm.variadic = (ifMemcpySpec ctx).variadic ∧
    (∀ m os args, (strict = true → os.readBudget.isSome = true) → (ifMemcpySpec ctx).pre m os args →
      cm.pre m os args) ∧
    cm.post = (ifMemcpySpec ctx).post

theorem vcBranch_i32_one {Kt Kf : Prop} (h : Kt) : vcBranch (.int .i32 1) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun _ => h, fun hn => absurd (by decide) hn⟩

theorem vcBranch_i32_zero {Kt Kf : Prop} (h : Kf) : vcBranch (.int .i32 0) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun hn => absurd rfl hn, fun _ => h⟩

theorem vcReadHeapPlace_of {prog : Prog} {s : SymState} {mv : List String} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hna : isNonAggRvalTy ty = true) (hua : ∀ a n, ty.unqual ≠ .array a n)
    (hblk : ∃ blk, s.mem.blocks b = some blk)
    (hrd : Sem.readVal prog.tags s.mem b off ty = some v) (hK : K v ty.decay s mv []) :
    vcReadHeapPlace prog s mv [] b off ty K := by
  unfold vcReadHeapPlace
  split
  · rename_i a n h; exact absurd h (hua a n)
  · exact ⟨hna, hblk, fun _ h => absurd h List.not_mem_nil, by rw [hrd]; exact hK⟩

/-- `state->head->fld` as an rvalue. -/
theorem vc_head_rd {ctx : IfCtx} {contracts : ContractEnv} {rv : IfRegs} {sf : IfFields}
    {sv : IfStkVals} {s : SymState} {mv : List String} {hb : BlockId} {ho : Int64} {fld : String}
    {fo : Nat} {fty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s) (hh : sf.head = .ptr hb ho) (hmv : "state" ∉ mv)
    (hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld = some (fo, fty))
    (hplace : vcReadHeapPlace ctx.prog s mv [] hb (Int64.ofInt (ho.toInt + (fo : Int))) fty K) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv [] (.arrow (.arrow (.var "state") "head") fld) K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((56 : Nat) : Int)))
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some (.ptr hb ho) := by
    have h56 : Int64.ofInt ((0 : Int64).toInt + ((56 : Nat) : Int)) = Int64.ofNat 56 := rfl
    rw [h56, ← hh]; simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [vcExprR_arrow_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl]
  refine vcReadHeapPlace_of rfl (fun a n h => by simp [CTy.unqual] at h) ⟨stblk, hstb⟩ hrd ?_
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_f]
  exact hplace

/-- A write into a block other than the header cell keeps `IfHeadOk`. -/
theorem IfHeadOk0.step_buf {ctx : IfCtx} {m m' : Mem} {hb eb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk0 ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' eb lo hi)
    (hne : eb ≠ hb) : IfHeadOk0 ctx m' := by
  rcases h with h0 | ⟨⟨htc, hdj, ⟨ep, emax, np, nmax, cp, cmax, hep, hem, hnp, hnm,
    hcp, hcm, hwe, hwn, hwc, d1, d2, d3, d4, d5, d6⟩⟩, htie⟩
  · exact Or.inl h0
  have hhb : m'.blocks hb = m.blocks hb := hmut.2.1 hb (fun e => hne e.symm)
  have rf : ∀ f, readField? ctx.prog.tags m' ctx.head0 "gz_header_s" f =
      readField? ctx.prog.tags m ctx.head0 "gz_header_s" f := fun f => by
    rw [hptr]; exact readField?_congr_block _ hhb
  have rn : ∀ f, readNatField? ctx.prog.tags m' ctx.head0 "gz_header_s" f =
      readNatField? ctx.prog.tags m ctx.head0 "gz_header_s" f := fun f => by
    unfold readNatField?; rw [rf]
  have hW : ∀ p n, Writable m p n → Writable m' p n := by
    intro p n hw
    obtain ⟨b, off, blk, rfl, hb, hp, hin⟩ := hw
    by_cases hbe : b = eb
    · subst hbe
      obtain ⟨blk', hb', ⟨hsz, _, hpm, _, _⟩, _⟩ := hmut.2.2 blk hb
      exact ⟨b, off, blk', rfl, hb', hpm.trans hp, by simpa [Mem.inBounds, hsz] using hin⟩
    · exact ⟨b, off, blk, rfl, (hmut.2.1 b hbe).trans hb, hp, hin⟩
  have hWo : ∀ p n, (p = .null ∨ (Writable m p n ∧ DisjointFrom p (fun b => b ∈ ctx.iw.ownedList))) →
      (p = .null ∨ (Writable m' p n ∧ DisjointFrom p (fun b => b ∈ ctx.iw.ownedList))) := by
    intro p n hw
    rcases hw with e | ⟨hw, hd⟩
    · exact Or.inl e
    · exact Or.inr ⟨hW p n hw, hd⟩
  have htc' : TypedCell ctx.prog.tags m' ctx.head0 (.structTy "gz_header_s") := by
    rw [hptr] at htc ⊢; exact Zlib.Proof.Infback.TypedCell.congr_block hhb htc
  exact Or.inr ⟨⟨htc', hdj,
    ⟨ep, emax, np, nmax, cp, cmax, (rf _).trans hep, (fun hn => (rn _).trans (hem hn)), (rf _).trans hnp,
      (fun hn => (rn _).trans (hnm hn)), (rf _).trans hcp, (fun hn => (rn _).trans (hcm hn)),
      hWo ep emax hwe, hWo np nmax hwn, hWo cp cmax hwc, d1, d2, d3, d4, d5, d6⟩⟩,
    fun f hf => HdrFix.tr (rf f) (htie f hf)⟩

theorem IfHeadOk.step_buf {ctx : IfCtx} {m m' : Mem} {hb eb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' eb lo hi)
    (hne : eb ≠ hb) (hsb : eb ≠ ctx.sb) : IfHeadOk ctx m' :=
  ⟨IfHeadOk0.step_buf h.1 hptr hmut hne, h.2.of_sb_eq (hmut.2.1 _ (fun e => hsb e.symm))⟩

theorem ext_coerce_memcpy {m : Mem} {bd bs : BlockId} {od os_ : Int64} {c : Nat} (hc32 : c < 2 ^ 32) :
    Sem.coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .int .u64] false
      [(.ptr bd od, CTy.decay (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
        (.ptr bs os_, CTy.decay u8ConstPtrTy),
        (.int .u32 (BitVec.ofNat 32 c), CTy.decay (.int .u32))] =
      some [.ptr bd od, .ptr bs os_, .int .u64 (BitVec.ofNat 64 c)] := by
  have hn : (BitVec.ofNat 32 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, CTy.decay, bind,
    Option.bind, Sem.ofIntCast, IntKind.signed]
  change Val.int IntKind.u64 (BitVec.ofNat 64 (BitVec.ofNat 32 c).toNat) = Val.int IntKind.u64 (BitVec.ofNat 64 c)
  rw [hn]

theorem vcBinary_uInt_r {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    {k1 k2 k : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {t1 : CTy} {K : Val → CTy → Prop}
    (ht1 : t1.intKind? = some k) :
    vcBinary cfg tags m op (.int k1 bv1) t1 (.int k2 bv2) (.typedef "uInt" (.int .u32)) K =
      vcBinary cfg tags m op (.int k1 bv1) t1 (.int k2 bv2) (.int .u32) K := by
  unfold vcBinary; rw [ht1]; rfl

theorem vcBinary_uInt_l {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    {k1 k2 k : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {t2 : CTy} {K : Val → CTy → Prop}
    (ht2 : t2.intKind? = some k) :
    vcBinary cfg tags m op (.int k1 bv1) (.typedef "uInt" (.int .u32)) (.int k2 bv2) t2 K =
      vcBinary cfg tags m op (.int k1 bv1) (.int .u32) (.int k2 bv2) t2 K := by
  unfold vcBinary; rw [ht2]; rfl

abbrev uIntTy : CTy := .typedef "uInt" (.int .u32)

def extraMemcpyCall : AnnStmt :=
  .expr (.call (.var "memcpy") [
    .binary .add (.arrow (.arrow (.var "state") "head") "extra") (.var "len"),
    .var "next",
    .cond (.binary .gt (.var "copy") (.binary .sub (.arrow (.arrow (.var "state") "head") "extra_max") (.var "len")))
      (.binary .sub (.arrow (.arrow (.var "state") "head") "extra_max") (.var "len")) (.var "copy") ])

set_option linter.unusedSimpArgs false in
/-- The `zmemcpy` call itself. -/
theorem vc_extra_memcpy_call {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {hb : BlockId} {ho : Int64} {eb : BlockId} {eo : Int64} {eblk : Block} {ib : BlockId} {io : Int64}
    {lv c emax : Nat}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hmc : IfMemcpyContract ctx strict contracts)
    (hc : IfCore ctx rv sf sv s) (hh : sf.head = .ptr hb ho)
    (hhblk : ∃ blk, s.mem.blocks hb = some blk)
    (hrdE : Sem.readVal ctx.prog.tags s.mem hb (Int64.ofInt (ho.toInt + ((24 : Nat) : Int))) bytefPtrTy =
      some (.ptr eb eo))
    (hrdM : Sem.readVal ctx.prog.tags s.mem hb (Int64.ofInt (ho.toInt + ((36 : Nat) : Int))) uIntTy =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits emax)))
    (hlen : rv.len = .int .u32 (BitVec.ofNat 32 lv)) (hcp : rv.copy = .int .u32 (BitVec.ofNat 32 c))
    (hnx : rv.next = .ptr ib io)
    (hlv : lv < emax) (hemax : emax < 2 ^ 32) (hcle : c ≤ rv.have_) (hpos : 0 < c) (hc32 : c < 2 ^ 32)
    (hEblk : s.mem.blocks eb = some eblk) (hEperm : eblk.perm = .rw) (hE0 : 0 ≤ eo.toInt)
    (hEsz : eo.toInt.toNat + emax ≤ eblk.size)
    (hrdI : Readable s.mem (.ptr ib io) rv.have_) (hne : ib ≠ eb)
    (hk : ∀ m' lo hi, MemMutRange s.mem m' eb lo hi → BytesConcAt m' eb lo hi →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s extraMemcpyCall := by
  obtain ⟨cm, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ := hmc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hos0 : os = ctx.osIn := hc.frame.os_eq
  dsimp only at hhblk hrdE hrdM hEblk hrdI hk
  have hszE := eblk.sizeLt
  rw [ptrDiffLimit_val] at hszE
  have hoff : (Int64.ofInt (eo.toInt + (lv : Int))).toInt = eo.toInt + lv :=
    int64_ofInt_toInt (by omega) (by omega)
  have hlu_len : (mkIfRegs ctx rv).lookup "len" = some (rv.len, .int .u32) := rfl
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  have hlu_nx : (mkIfRegs ctx rv).lookup "next" = some (rv.next, u8ConstPtrTy) := rfl
  have hfl_e : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "extra" =
      some (24, bytefPtrTy) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "extra" = some _)
  have hfl_m : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "extra_max" =
      some (36, uIntTy) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "extra_max" = some _)
  unfold extraMemcpyCall
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  have hproto : ctx.prog.fnProtos "memcpy" =
      some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .int .u64], false) :=
    (congrFun ctx.h.base.prog_fnProtos_eq "memcpy").trans prog0_fnProtos_memcpy
  refine vcExprR_var_fnProto_if rfl rfl memcpy_not_global memcpy_not_enum (by decide) hproto ?_
  dsimp only [CTy.unqual]
  rw [hc_lu]
  refine ⟨hc_sym, hc_ret.symm, by rw [hc_ptys]; rfl, hc_var.symm, ?_⟩
  -- arg 1: `state->head->extra + len`
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vc_head_rd hc hh (by simp) hfl_e (vcReadHeapPlace_of rfl (fun a n h => by simp [CTy.unqual] at h)
    hhblk hrdE ?_)
  rw [vcExprR_var_mk, hlu_len, vcVarCont_some, hlen]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  erw [vcBinary_ptr_add_u32 (el := .typedef "Bytef" (.typedef "Byte" (.int .u8))) rfl rfl rfl hEblk hE0
    (by omega) (by omega)]
  -- arg 2: `next`
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_nx, vcVarCont_some, hnx]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  -- arg 3: the size
  rw [vcCallArgs_cons_mk, vcExprR_cond_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some, hcp]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_binary_mk]
  refine vc_head_rd hc hh (by simp) hfl_m (vcReadHeapPlace_of rfl (fun a n h => by simp [CTy.unqual] at h)
    hhblk hrdM ?_)
  rw [vcExprR_var_mk, hlu_len, vcVarCont_some, hlen]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay]
  try rw [vcBinary_uInt_l rfl]
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.ib_bv_sub (Nat.le_of_lt hlv) hemax]
  erw [Zlib.Proof.Infback.vcBinary_gt_u32_u32]
  refine ⟨trivial, ?_⟩
  have hcap : emax - lv < 2 ^ 32 := by omega
  change vcBranch (.int .i32 (if Sem.cmpOrd .gt ((BitVec.ofNat 32 c).toNat : Int)
    ((BitVec.ofNat 32 (emax - lv)).toNat : Int) then 1 else 0)) _ _
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt hcap]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have hgt' : emax < lv + c := by
      refine Classical.byContradiction fun hcon => ?_
      have hng : ¬ ((c : Int) > ((emax - lv : Nat) : Int)) := by omega
      apply hgt; simp [Sem.cmpOrd]; omega
    rw [vcExprR_binary_mk]
    refine vc_head_rd hc hh (by simp) hfl_m (vcReadHeapPlace_of rfl (fun a n h => by simp [CTy.unqual] at h)
      hhblk hrdM ?_)
    rw [vcExprR_var_mk, hlu_len, vcVarCont_some, hlen]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    try dsimp only [CTy.decay]
    try rw [vcBinary_uInt_l rfl]
    erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
    refine ⟨fun h => Bool.noConfusion h, ?_⟩
    have hsub := Zlib.Proof.Infback.ib_bv_sub (Nat.le_of_lt hlv) hemax
    erw [hsub]
    · rw [vcCallArgs_nil_mk]
      dsimp only [List.nil_append, List.cons_append]
      rw [hc_ptys, hc_var]
      dsimp only [ifMemcpySpec, memcpySpec, CallSpec.of_ext]
      have hn32 : (emax - lv) < 2 ^ 32 := by omega
      erw [ext_coerce_memcpy hn32]
      try dsimp only
      have hwrit : Writable m (.ptr eb (Int64.ofInt (eo.toInt + (lv : Int)))) (emax - lv) :=
        ⟨eb, _, eblk, rfl, hEblk, hEperm, inBounds_iff.mpr ⟨by rw [hoff]; omega, by rw [hoff]; omega⟩⟩
      obtain ⟨bytes, bblk, hbb, _, hin_b, hrdb, hlen_b, hconcr, hpre⟩ :=
        memcpy_pre_of_readable_writable (os := os) (n := BitVec.ofNat 64 (emax - lv)) hrdI (by omega) hwrit hne
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      rw [hEblk] at hbb; cases hbb
      refine ⟨hc_pre m os _ (fun hs => by rw [hos0]; exact hbud hs) hpre, fun rv' m' os' hpo => ?_⟩
      rw [hc_post] at hpo
      obtain ⟨bd, bs', od, os_, n', hargs, _, hos, hnext', hother, hwr'⟩ := hpo
      injection hargs with h1 h2
      injection h2 with h2 h3
      injection h3 with h3 _
      injection h1 with hb1 ho1
      injection h2 with hb2 ho2
      injection h3 with _ hn3
      subst hb1 ho1 hb2 ho2 hn3 hos
      have hn64 : (BitVec.ofNat 64 (emax - lv)).toNat = (emax - lv) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hn64] at hwr' hrdb
      obtain ⟨eblk', heb', hwa⟩ := hwr' eblk _ hEblk hrdb
      obtain ⟨hmut, hrdW, _⟩ := memcpy_post_facts hlen_b hconcr hEblk hin_b hnext' hother heb' hwa
      exact hk m' _ _ hmut (BytesConcAt.of_readable hrdW)
  · have hle' : lv + c ≤ emax := by
      refine Classical.byContradiction fun hcon => ?_
      have hg : (c : Int) > ((emax - lv : Nat) : Int) := by omega
      apply hle; simp [Sem.cmpOrd, IntKind.bits]; omega
    rw [vcExprR_var_mk, hlu_cp, vcVarCont_some, hcp]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    · rw [vcCallArgs_nil_mk]
      dsimp only [List.nil_append, List.cons_append]
      rw [hc_ptys, hc_var]
      dsimp only [ifMemcpySpec, memcpySpec, CallSpec.of_ext]
      have hn32 : c < 2 ^ 32 := by omega
      erw [ext_coerce_memcpy hn32]
      try dsimp only
      have hwrit : Writable m (.ptr eb (Int64.ofInt (eo.toInt + (lv : Int)))) c :=
        ⟨eb, _, eblk, rfl, hEblk, hEperm, inBounds_iff.mpr ⟨by rw [hoff]; omega, by rw [hoff]; omega⟩⟩
      obtain ⟨bytes, bblk, hbb, _, hin_b, hrdb, hlen_b, hconcr, hpre⟩ :=
        memcpy_pre_of_readable_writable (os := os) (n := BitVec.ofNat 64 c) hrdI (by omega) hwrit hne
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      rw [hEblk] at hbb; cases hbb
      refine ⟨hc_pre m os _ (fun hs => by rw [hos0]; exact hbud hs) hpre, fun rv' m' os' hpo => ?_⟩
      rw [hc_post] at hpo
      obtain ⟨bd, bs', od, os_, n', hargs, _, hos, hnext', hother, hwr'⟩ := hpo
      injection hargs with h1 h2
      injection h2 with h2 h3
      injection h3 with h3 _
      injection h1 with hb1 ho1
      injection h2 with hb2 ho2
      injection h3 with _ hn3
      subst hb1 ho1 hb2 ho2 hn3 hos
      have hn64 : (BitVec.ofNat 64 c).toNat = c := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hn64] at hwr' hrdb
      obtain ⟨eblk', heb', hwa⟩ := hwr' eblk _ hEblk hrdb
      obtain ⟨hmut, hrdW, _⟩ := memcpy_post_facts hlen_b hconcr hEblk hin_b hnext' hother heb' hwa
      exact hk m' _ _ hmut (BytesConcAt.of_readable hrdW)

theorem extraMemThen_eq : extraMemThen = .block [extraMemcpyCall] := rfl

set_option linter.unusedSimpArgs false in
/-- `hG17m` of `vc_extra_case5` for a supplied header. -/
theorem extraMem_holds {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {sf : IfFields} {sv : IfStkVals}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hmc : IfMemcpyContract ctx strict contracts) (hnn : ctx.head0 ≠ .null)
    (rv1 : IfRegs) (s1 : SymState) (k' : ContPost) (c : Nat) (h1 : HdrState ctx n rv1 sf sv s1)
    (hcp : rv1.copy = .int .u32 (BitVec.ofNat 32 c)) (hpos : 0 < c) (hle : c ≤ rv1.have_)
    (hleL : c ≤ sf.length.toNat)
    (hk : ∀ s' rv', HdrState ctx n rv' sf sv s' → rv'.copy = rv1.copy → rv'.have_ = rv1.have_ →
        rv'.next = rv1.next → k'.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraMemIf := by
  have hc1 := h1.core
  rcases s1 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv1 := hc1.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc1.stack_eq
  subst hregs0 hstk0
  have hho : IfHeadOk ctx m := h1.headOk
  rcases hho with ⟨h0 | ⟨⟨htc, _, ⟨ep, emax, _, _, _, _, hep, hem, _, _, _, _, hwe, _, _, d1, _⟩⟩, hfix⟩, hhoT⟩
  · exact absurd h0 hnn
  obtain ⟨hb, ho, hblk, hptr, hbk, _, _, _⟩ := htc
  have hh : sf.head = .ptr hb ho := h1.headC.trans hptr
  have hlu_st : (mkIfRegs ctx rv1).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_len : ∀ r : IfRegs, (mkIfRegs ctx r).lookup "len" = some (r.len, .int .u32) := fun _ => rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  have hfl_e : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "extra" =
      some (24, bytefPtrTy) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "extra" = some _)
  have hfl_w : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "was" = some (8320, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "was" = some _)
  have hrdW := hc1.state_at (8320, 4, .int .u32, fun sf => .int .u32 sf.was) (by simp [ifFieldTable])
  have hfl_m : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "extra_max" =
      some (36, uIntTy) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "extra_max" = some _)
  have hrdE : Sem.readVal ctx.prog.tags m hb (Int64.ofInt (ho.toInt + ((24 : Nat) : Int))) bytefPtrTy =
      some ep := by
    rw [hptr, readField?_gz_eq (fd := ⟨"extra", 24, bytefPtrTy, 8, 8⟩) (by zlib_schema_field_tac)] at hep
    exact hep
  have hep' := hep
  have hua : ∀ (t : CTy), (t = bytefPtrTy ∨ t = uIntTy) → ∀ a n, t.unqual ≠ .array a n := by
    intro t ht a n h; rcases ht with rfl | rfl <;> simp [CTy.unqual] at h
  have hblk' : ∃ blk, (⟨mkIfRegs ctx rv1, ctx.stkEnv, m, os⟩ : SymState).mem.blocks hb = some blk := ⟨_, hbk⟩
  rw [extraMemIf_eq, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_binary_mk,
    vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  refine vcReadHeapPlace_of rfl (fun a n h => by simp [CTy.unqual] at h) (by obtain ⟨stblk, hstb, _⟩ := hc1.base.st_meta; exact ⟨stblk, hstb⟩)
    (v := .ptr hb ho) (by
      have h56 : Int64.ofInt ((0 : Int64).toInt + ((56 : Nat) : Int)) = Int64.ofNat 56 := rfl
      rw [h56, ← hh]; simpa [Sem.readVal, CTy.unqual] using hc1.state_at.rd_head) ?_
  try dsimp only
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [vcBinary_ptr_zero_ne]
  split
  rotate_left
  · rename_i hnp; exact absurd (by decide) hnp
  refine vcBranch_i32_one ?_
  rw [show extraMemC2 = .binary .ne (.arrow (.arrow (.var "state") "head") "extra") (.lit 0) from rfl,
    vcExprR_binary_mk]
  refine vc_head_rd hc1 hh (by simp) hfl_e (vcReadHeapPlace_of rfl (hua _ (Or.inl rfl)) hblk' hrdE ?_)
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  rcases hwe with hnull | ⟨hwE, _⟩
  · subst hnull
    erw [vcBinary_null_zero_ne]
    split
    · exact vcBranch_i32_zero (vcBranch_i32_zero (vcBranch_i32_zero (vcBranch_i32_zero (hk _ rv1 h1 rfl rfl rfl))))
    · rename_i hnp; exact absurd (by decide) hnp
  obtain ⟨eb, eo, eblk, rfl, hEblk, hEperm, hEin⟩ := hwE
  have hmax := hem (by simp)
  rw [hptr] at hmax
  obtain ⟨hem32, hrdM⟩ := Zlib.Proof.readVal_u32_of_readNatField?_schema (gzHeaderLayoutOK_of_init ctx.h) rfl
    (fd := ⟨"extra_max", 36, uIntTy, 4, 4⟩) (by zlib_schema_field_tac) rfl hmax
  obtain ⟨hE0, hEsz⟩ := inBounds_iff.mp hEin
  erw [vcBinary_ptr_zero_ne]
  split
  rotate_left
  · rename_i hnp; exact absurd (by decide) hnp
  refine vcBranch_i32_one (vcBranch_i32_one ?_)
  rw [extraLengthGuard, vcExprR_binary_mk]
  refine if_read_length hc1 (by simp) rfl ?_
  refine if_read_state_u32 hc1 hfl_w hrdW (by simp) rfl ?_
  try dsimp only [CTy.decay]
  try rw [vcBinary_uInt_r rfl]
  erw [Zlib.Proof.Infback.vcBinary_le_u32_u32]
  refine ⟨trivial, ?_⟩
  change vcBranch (.int .i32 (if Sem.cmpOrd .le (sf.length.toNat : Int) (sf.was.toNat : Int)
    then 1 else 0)) _ _
  by_cases hLe : sf.length.toNat ≤ sf.was.toNat
  case neg =>
    have hcmp : Sem.cmpOrd .le (sf.length.toNat : Int) (sf.was.toNat : Int) = false := by
      simp [Sem.cmpOrd, hLe]
    simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
    exact vcBranch_i32_zero (vcBranch_i32_zero (vcBranch_i32_zero (hk _ rv1 h1 rfl rfl rfl)))
  have hcmp : Sem.cmpOrd .le (sf.length.toNat : Int) (sf.was.toNat : Int) = true := by
    simp [Sem.cmpOrd, hLe]
  simp only [hcmp, ↓reduceIte]
  refine vcBranch_i32_one (vcBranch_i32_one ?_)
  -- `(len = state->was - state->length) < head->extra_max`
  rw [show extraMemC3 = .binary .lt (.paren (.assign .eq (.var "len") (.binary .sub
      (.arrow (.var "state") "was") (.arrow (.var "state") "length"))))
      (.arrow (.arrow (.var "state") "head") "extra_max") from rfl,
    vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_assign_var_mk, hlu_len, vcAssignVarCont_some,
    vcExprR_binary_mk]
  refine if_read_state_u32 hc1 hfl_w hrdW (by simp) rfl ?_
  refine if_read_length hc1 (by simp) rfl ?_
  try dsimp only [CTy.decay]
  try rw [vcBinary_uInt_l rfl]
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  have hsub : sf.was - sf.length = BitVec.ofNat 32 (sf.was.toNat - sf.length.toNat) := by
    have eq := Zlib.Proof.Infback.ib_bv_sub hLe sf.was.isLt
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using eq
  erw [hsub]
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_len, vcAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨rfl, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  let lv := sf.was.toNat - sf.length.toNat
  let rv2 : IfRegs := { rv1 with len := .int .u32 (BitVec.ofNat 32 lv) }
  have hset : (mkIfRegs ctx rv1).set "len" (.int .u32 (BitVec.ofNat 32 lv)) (.int .u32) = mkIfRegs ctx rv2 := rfl
  try dsimp only
  rw [hset]
  have hc2 : IfCore ctx rv2 sf sv ⟨mkIfRegs ctx rv2, ctx.stkEnv, m, os⟩ :=
    hc1.with_regs rv2 hc1.ret_ty (Or.inl ⟨_, rfl⟩) hc1.from_ty hc1.copy_ty hc1.bits_le hc1.hold_lt
      hc1.in_eq hc1.left_le hc1.out_le hc1.in_buf hc1.out_buf
  have hblk2 : ∃ blk, (⟨mkIfRegs ctx rv2, ctx.stkEnv, m, os⟩ : SymState).mem.blocks hb = some blk := ⟨_, hbk⟩
  refine vc_head_rd hc2 hh (by simp) hfl_m (vcReadHeapPlace_of rfl (hua _ (Or.inr rfl)) hblk2 hrdM ?_)
  try dsimp only [CTy.decay]
  try rw [vcBinary_uInt_r rfl]
  erw [Zlib.Proof.Infback.vcBinary_lt_u32_u32]
  refine ⟨trivial, ?_⟩
  have hlv32 : lv < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) sf.was.isLt
  have e1 : (BitVec.ofNat IntKind.u32.bits lv).toNat = lv := by
    change (BitVec.ofNat 32 lv).toNat = lv; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlv32]
  have e2 : (BitVec.ofNat IntKind.u32.bits emax).toNat = emax := by
    change (BitVec.ofNat 32 emax).toNat = emax; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hem32]
  erw [e1, e2]
  by_cases hlt : lv < emax
  · have hcmp : Sem.cmpOrd .lt (lv : Int) (emax : Int) = true := by simp [Sem.cmpOrd]; omega
    simp only [hcmp, ↓reduceIte]
    refine vcBranch_i32_one (vcBranch_i32_one ?_)
    -- the `zmemcpy`
    rw [extraMemThen_eq, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
    rcases hc1.in_buf.2.1 with hz | hrdI
    · omega
    have hrdI' := hrdI
    obtain ⟨ib, io, _, hnx, _⟩ := hrdI'
    have hhbE : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 eb := by
      rcases hfix "extra" (by simp) with e | ⟨_, e⟩
      · exact Or.inr ⟨"extra", by simp, _, e.symm.trans hep', rfl⟩
      · rw [e] at hep'; cases hep'
    obtain ⟨_, _, _, _, hneIn⟩ := ctx.hheadBlks eb hhbE
    have hAI : 0 < ctx.availIn0 := by have := hc1.in_buf.1; omega
    have hpbI : PtrBlock ctx.nextIn0 = some ib := by
      rcases hc1.in_buf.2.2 with ⟨_, hn⟩ | ⟨ib0, io0, hn0, _, _, hn⟩
      · rw [← hn, hnx]; rfl
      · rw [hnx] at hn; injection hn with e1 _; rw [hn0, e1]; rfl
    have hne : ib ≠ eb := fun he => hneIn hAI (by rw [hpbI, he])
    have hne_eh : eb ≠ hb := fun he => d1 hb (by rw [hptr]; rfl) (by rw [← he]; rfl)
    have hc32 : c < 2 ^ 32 := Nat.lt_of_le_of_lt hleL sf.length.isLt
    rw [hnx] at hrdI
    refine vc_extra_memcpy_call hbud hmc hc2 hh hblk2 hrdE hrdM rfl hcp hnx hlt hem32 hle hpos hc32
      hEblk hEperm hE0 hEsz hrdI hne (fun m' lo hi hmut hconcW => ?_)
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx rv2, ctx.stkEnv, m', os⟩)
      (rLen := (mkIfRegs ctx rv2).length) (sLen := ctx.stkEnv.length) rfl rfl]
    have hsome : (m.blocks eb).isSome = true := by rw [hEblk]; rfl
    have hc3 := hc2.step_head_mut hmut hhbE hsome (fun _ => hconcW)
    exact hk _ rv2 (hdr_step h1 hc3 rfl h1.lo h1.hi (IfMsgOk.step_head h1.msg hmut hhbE)
      (IfHeadOk.step_buf h1.headOk hptr hmut hne_eh (ctx.headBlk_ne_sb hhbE)) (Nat.le_refl _) (Nat.le_refl _) rfl rfl
      (hofr := HdOutFr.of_head hmut hhbE (fun blk h => by rw [hEblk] at h; cases h; exact hEperm))) rfl rfl rfl
  · have hcmp : Sem.cmpOrd .lt (lv : Int) (emax : Int) = false := by simp [Sem.cmpOrd]; omega
    simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_i32_zero (vcBranch_i32_zero (hk _ rv2 ?_ rfl rfl rfl))
    exact hdr_step h1 hc2 rfl h1.lo h1.hi h1.msg h1.headOk (Nat.le_refl _) (Nat.le_refl _) rfl rfl

/-- `case EXTRA:` fully proved (inputs: the contract environments, the EXTRA entry fact). -/
theorem vc_extra_case_full {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts) (hmc : IfMemcpyContract ctx strict contracts)
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16185) (hK : IfCaseK ctx n k)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16186 → sf'.length = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (extraTail ++ rest) :=
  vc_extra_case5 hctr hrest h hmode hK
    (fun hnn _ rv1 s1 k' c h1 hcp hpos hle hleL hk =>
      extraMem_holds hbud hmc hnn rv1 s1 k' c h1 hcp hpos hle hleL hk) hnext

end Zlib.Proof.InflateMain
