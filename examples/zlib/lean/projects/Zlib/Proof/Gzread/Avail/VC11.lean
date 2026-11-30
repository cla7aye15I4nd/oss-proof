import Zlib.Proof.Gzread.Avail.VC10

/-! # `gz_avail`, `HB`: `strm->avail_in += got; strm->next_in = state->in;` (`Zlib.Proof.GzreadAvailVC11`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzAvail_fl_strm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {fld : String} {fd : FieldDesc} (hf : zStreamSchema.field? fld = some fd) :
    fieldLayout? prog.tags (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) fld = some (fd.off, fd.ty) := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  rw [← fieldLayout?_unqual, show (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).unqual = zStreamSchema.ty from rfl, ← hname]
  exact (zStreamLayoutOK_of_init h).fieldLayoutSome fd hmem

theorem vcBinary_uInt_add_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop} (hk : K (.int .u32 (a + b)) (.int .u32)) :
    vcBinary cfg tags m .add (.int .u32 a) (CTy.typedef "uInt" (CTy.int IntKind.u32)) (.int .u32 b) (.int .u32) K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) + BitVec.ofInt 32 (↑b.toNat) = a + b by simp) ▸ hk

theorem gzAvail_u32_id (x : BitVec 32) : Sem.ofIntCast .u32 (valIntNum .u32 x) = .int .u32 x := by
  simp only [Sem.ofIntCast, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  exact congrArg (Val.int .u32) (BitVec.eq_of_toNat_eq (by simp; exact Nat.mod_eq_of_lt x.isLt))

abbrev gzAvailOffA : Int64 := Int64.ofInt ((Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))).toInt + ((8 : Nat) : Int))
abbrev gzAvailOffN : Int64 := Int64.ofInt ((Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))).toInt + ((0 : Nat) : Int))

theorem gzAvail_assigns {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {m : Mem} {os : OSState} {gz bid : BlockId} {mm : Mem} {osm : OSState}
    {gblk : Block} {A : Nat} {hv : BitVec 32}
    (hgzm : mm.blocks gz = some gblk) (hgotb : (mm.blocks bid).isSome = true)
    (hgot : Sem.readVal prog.tags mm bid 0 (.int .u32) = some (.int .u32 hv))
    (hold : Sem.readVal prog.tags mm gz gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32)) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits A)))
    (Hnext : ∀ m4, Sem.writeVal mm gz gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32))
        (.int .u32 (BitVec.ofNat 32 A + hv)) = some m4 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        (gzAvailBlockK (gzAvailK0 prog gEnv m0 os0 m os gz bid))
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
            ("state", .ptr gz 0, gzAvailStateTy)], stack := [("got", bid, .int .u32)], mem := m4, os := osm }
        ((gzAvailInnerList strict).drop 3))
    (Hw : ∃ m4, Sem.writeVal mm gz gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32))
        (.int .u32 (BitVec.ofNat 32 A + hv)) = some m4) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        (gzAvailBlockK (gzAvailK0 prog gEnv m0 os0 m os gz bid))
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
            ("state", .ptr gz 0, gzAvailStateTy)], stack := [("got", bid, .int .u32)], mem := mm, os := osm }
        ((gzAvailInnerList strict).drop 2) := by
  dsimp only [gzAvailInnerList, gzAvailRefillBlock, gzAvailBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzAvailCfg, gzreadTU_fn_gz_avail]
  simp only [List.drop, List.contains, List.elem, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard; unfold vcExprL; unfold vcExprR
  try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ↓reduceIte]
  simp only [↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [gzAvail_fl_strm h (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)]
  dsimp only
  simp only [show isAggTy (CTy.typedef "uInt" (CTy.int IntKind.u32)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  unfold vcExprR
  try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ↓reduceIte]
  try simp only [↓reduceIte]
  dsimp only [vcReadHeapPlace, CTy.unqual, isNonAggRvalTy]
  refine ⟨rfl, Option.isSome_iff_exists.mp hgotb, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  rw [hgot]
  dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨⟨gblk, hgzm⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  rw [hold]
  dsimp only [CTy.decay]
  refine vcBinary_uInt_add_u32 ?_
  refine Zlib.Proof.GzlibCore.vcCast_int (k := .u32) rfl ?_
  rw [gzAvail_u32_id]
  refine ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m4, hw4⟩ := Hw
  erw [hw4]
  exact Hnext m4 hw4

/-- `gz_avail` as the `gz_avail` field of `FrozenGzreadSpecs`, with the copy statement discharged:
the remaining obligation is the part of the refill block after the copy (`GzAvailAfterCopyVC`). -/
noncomputable def gzAvailSpecOfAfterCopy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (BS : ∀ m os (gw : GzWitness), GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzAvailAfterCopyVC prog false (gzAvailSpecs L).toContracts gEnv m0 os0 m os gw.gzBid)
    (BT : ∀ m os (gw : GzWitness), GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      GzAvailAfterCopyVC prog true (gzAvailSpecs L).toTermSpecs.toContracts gEnv m0 os0 m os gw.gzBid) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  gzAvailSpecOfBlock h userExt L (fun m os gw hp => gzAvail_blockVC h hp (BS m os gw hp))
    (fun m os gw hp hb => gzAvail_blockVC h hp (BT m os gw hp hb))

end Zlib.Proof
