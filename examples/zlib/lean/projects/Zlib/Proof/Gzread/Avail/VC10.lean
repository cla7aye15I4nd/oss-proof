import Zlib.Proof.Gzread.Avail.VC9

/-! # `gz_avail`, `HB`: the `gz_load` call (`Zlib.Proof.GzreadAvailVC10`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem readField?_u32_of_readNat {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32) (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stTag) fld = some (fd.off, fd.ty) := by
    rw [← hty, ← hname]; exact hok.fieldLayoutSome fd hmem
  have hrv := (readVal_u32_of_readNatField?_schema hok hty hf hfty hrn).2
  unfold readField?
  simpa [hfl] using hrv

theorem coerceCallArgs_gz_load {m : Mem} (gz bb hb : BlockId) (bo hoff : Int64) (len : BitVec 32)
    {t1 t2 t4 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_load.params.map (·.ty)) false
      [(.ptr gz 0, t1), (.ptr bb bo, t2), (.int .u32 len, .int .u32), (.ptr hb hoff, t4)] =
      some [.ptr gz 0, .ptr bb bo, .int .u32 len, .ptr hb hoff] := by
  simp [gzreadTU_fn_gz_load, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast,
    IntKind.signed, guard]
  exact congrArg (Val.int .u32) (BitVec.eq_of_toNat_eq (by simp; exact Nat.mod_eq_of_lt len.isLt))

theorem vcBinary_ptr_add_u8_uInt {tags : TypeEnv} {m : Mem} {b : BlockId} {xOff : Nat} {nBv : BitVec 32} {blk : Block}
    (hb : m.blocks b = some blk) (hle : xOff + nBv.toNat ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofNat (xOff + nBv.toNat))) (.ptr (.int .u8))) :
    vcBinary zlibPointerConfig tags m .add (.ptr b (Int64.ofNat xOff)) (.ptr (.int .u8)) (.int .u32 nBv)
      (.typedef "uInt" (.int .u32)) K :=
  vcBinary_ptr_add_u8_u32_gr hb hle hk

theorem vcBinary_u32_sub_uInt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop} (hk : K (.int .u32 (a - b)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 a) (.int .u32) (.int .u32 b) (.typedef "uInt" (.int .u32)) K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) - BitVec.ofInt 32 (↑b.toNat) = a - b by simp) ▸ hk

theorem gzAvail_loadCall {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {m : Mem} {os : OSState} {gz bid inBid : BlockId}
    {mm : Mem} {osm : OSState} {sz A : Nat} {blk : Block} {vals : FieldVals}
    (hc : contracts "gz_load" = some c) (hsym : c.sym = "gz_load") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_load.params.map (·.ty)) (hva : c.variadic = false)
    (hsat : StructAt prog.tags mm gz 0 gzStateSchema true vals)
    (hvin : vals "in" = some (.ptr inBid 0)) (hvsz : vals "size" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits sz)))
    (hav : readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits A)))
    (hinb : mm.blocks inBid = some blk) (hAle : A ≤ blk.size) (hA32 : A < 2 ^ 32)
    (Hpre : c.pre mm osm [.ptr gz 0, .ptr inBid (Int64.ofNat (0 + (BitVec.ofNat IntKind.u32.bits A).toNat)),
      .int .u32 (BitVec.ofNat IntKind.u32.bits sz - BitVec.ofNat IntKind.u32.bits A), .ptr bid 0])
    (Hrv : ∀ rv m' os', c.post mm osm [.ptr gz 0, .ptr inBid (Int64.ofNat (0 + (BitVec.ofNat IntKind.u32.bits A).toNat)),
      .int .u32 (BitVec.ofNat IntKind.u32.bits sz - BitVec.ofNat IntKind.u32.bits A), .ptr bid 0] rv m' os' →
      ∃ r, rv = .int .i32 r)
    (Hfail : ∀ m' os', c.post mm osm [.ptr gz 0, .ptr inBid (Int64.ofNat (0 + (BitVec.ofNat IntKind.u32.bits A).toNat)),
      .int .u32 (BitVec.ofNat IntKind.u32.bits sz - BitVec.ofNat IntKind.u32.bits A), .ptr bid 0]
        (.int .i32 (BitVec.ofInt 32 (-1))) m' os' →
      FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) (m'.freeStack [bid]) os')
    (Hok : ∀ r m' os', c.post mm osm [.ptr gz 0, .ptr inBid (Int64.ofNat (0 + (BitVec.ofNat IntKind.u32.bits A).toNat)),
      .int .u32 (BitVec.ofNat IntKind.u32.bits sz - BitVec.ofNat IntKind.u32.bits A), .ptr bid 0] (.int .i32 r) m' os' →
      r.toInt ≠ -1 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        (gzAvailBlockK (gzAvailK0 prog gEnv m0 os0 m os gz bid))
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
            ("state", .ptr gz 0, gzAvailStateTy)], stack := [("got", bid, .int .u32)], mem := m', os := os' }
        ((gzAvailInnerList strict).drop 2)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        (gzAvailBlockK (gzAvailK0 prog gEnv m0 os0 m os gz bid))
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
            ("state", .ptr gz 0, gzAvailStateTy)], stack := [("got", bid, .int .u32)], mem := mm, os := osm }
        ((gzAvailInnerList strict).drop 1) := by
  dsimp only [gzAvailInnerList, gzAvailRefillBlock, gzAvailBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzAvailCfg, gzreadTU_fn_gz_avail]
  simp only [List.drop, List.contains, List.elem, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  unfold vcExprR; unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_load ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  gz_read h, hsat, "in"
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
    (pty := gzAvailStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))
    (v := .int .u32 (BitVec.ofNat IntKind.u32.bits A)) (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
  dsimp only [CTy.decay]
  have hAnat : (BitVec.ofNat IntKind.u32.bits A).toNat = A := by
    simp only [BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl, Nat.mod_eq_of_lt hA32]
  have hAnat' : (BitVec.ofNat 32 A).toNat = A := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA32]
  refine vcBinary_ptr_add_u8_u32_gr (xOff := 0) (nBv := BitVec.ofNat 32 A) hinb (by omega) ?_
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  gz_read h, hsat, "size"
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
    (pty := gzAvailStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))
    (v := .int .u32 (BitVec.ofNat IntKind.u32.bits A)) (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
  dsimp only [CTy.decay]
  refine vcBinary_u32_sub_gr ?_
  rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_var_mk]
  refine ⟨rfl, ?_⟩
  dsimp only [List.lookup, String.reduceBEq, ↓reduceIte]
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, coerceCallArgs_gz_load]
  dsimp only
  refine ⟨Hpre, fun rv m' os' hpo => ?_⟩
  obtain ⟨r, rfl⟩ := Hrv rv m' os' hpo
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  rw [hret]
  refine vcBinary_i32_eq (a' := r) (ha := ⟨rfl⟩) ?_
  have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
  by_cases hr : r.toInt = -1
  · have hr' : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr]; decide)
    subst hr'
    refine vcBranch_int_ne_zero (by simp; decide) ?_
    rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]
    exact Hfail m' os' hpo
  · refine vcBranch_int_eq_zero (by
      split
      · rename_i hc; exact absurd ((of_decide_eq_true hc).trans hm1) hr
      · rfl) ?_
    exact Hok r m' os' hpo hr

end Zlib.Proof
