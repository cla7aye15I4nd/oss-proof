import Zlib.Proof.Inflate.Main.MidAsm

/-!
# `Zlib.Proof.InflateMainMidVC` — statements 31..32 of `inflate()` (the `hvc` input)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifm_vcBinary_ptr_sub_int {cfg tags m b o k2 bv2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.ptr b o) t1 (.int k2 bv2) t2 K =
      match Sem.applyBinary cfg tags m .sub (.ptr b o) t1 (.int k2 bv2) t2 with
      | some (rv, rt) => K rv rt
      | none => False := by
  unfold vcBinary
  have hne : (BinOp.sub == .eq || BinOp.sub == .ne) = false := rfl
  cases t1.intKind? <;> cases t2.intKind? <;> simp only [hne, Bool.and_false] <;> rfl

private theorem ifm_readable_sub {m : Mem} {b : BlockId} {off : Int64} {n k n' : Nat}
    (h : Readable m (.ptr b off) n) (hk : k + n' ≤ n) :
    Readable m (.ptr b (Int64.ofInt (off.toInt + k))) n' := by
  obtain ⟨_, _, blk, hp, hb, hin, hby⟩ := h
  cases hp
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have hs := blk.sizeLt
  rw [ptrDiffLimit_val] at hs
  have ho : (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k := int64_ofInt_toInt (by omega) (by omega)
  refine ⟨b, _, blk, rfl, hb, inBounds_iff.mpr ⟨by rw [ho]; omega, by rw [ho]; omega⟩, fun i hi => ?_⟩
  have hn : (Int64.ofInt (off.toInt + k)).toInt.toNat + i = off.toInt.toNat + (k + i) := by rw [ho]; omega
  rw [hn]; exact hby (k + i) (by omega)

private theorem ifm_evalPtrAdd_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {wb : BlockId} {off : Int64}
    {wblk : Block} {idx : Int} {el : CTy} (hsz1 : sizeofTy tags el = 1) (hb : m.blocks wb = some wblk)
    (h0 : 0 ≤ off.toInt + idx) (h1 : off.toInt + idx ≤ wblk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr wb off) el idx = some (.ptr wb (Int64.ofInt (off.toInt + idx))) := by
  unfold Sem.evalPtrAdd
  by_cases hz : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [hz, ↓reduceIte]
    have hi : idx = 0 := by simp at hz; exact hz.1
    subst hi; simp only [Int.add_zero, Int64.ofInt_toInt]
  · simp only [Bool.not_eq_true] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    simp [hb, hsz1, bind, Option.bind, guard, h0, h1, Pure.pure]

def ifmUpdCall (f : String) : CExpr :=
  .call (.var f) [.arrow (.var "state") "check",
    .paren (.binary .sub (.arrow (.var "strm") "next_out") (.var "out")), .var "out"]

def ifmUpdE : CExpr :=
  .paren (.cond (.arrow (.var "state") "flags") (ifmUpdCall "crc32") (ifmUpdCall "adler32"))

def ifmUpdC : CExpr := .logAnd (.paren (.binary .bitAnd (.arrow (.var "state") "wrap") (.lit 4))) (.var "out")

def ifmDataTypeE : CExpr :=
  .binary .add (.binary .add (.binary .add (.cast (.int .i32) (.arrow (.var "state") "bits"))
      (.paren (.cond (.arrow (.var "state") "last") (.lit 64) (.lit 0))))
      (.paren (.cond (.binary .eq (.arrow (.var "state") "mode") (.var "TYPE")) (.lit 128) (.lit 0))))
    (.paren (.cond (.logOr (.binary .eq (.arrow (.var "state") "mode") (.var "LEN_"))
        (.binary .eq (.arrow (.var "state") "mode") (.var "COPY_"))) (.lit 256) (.lit 0)))

theorem ifm_mid_eq : (ifLeaveAnn.drop 7).take 2 =
    [ .ifStmt ifmUpdC (.expr (.assign .eq (.arrow (.var "strm") "adler")
        (.assign .eq (.arrow (.var "state") "check") ifmUpdE))) none,
      .expr (.assign .eq (.arrow (.var "strm") "data_type") ifmDataTypeE) ] := rfl

/-- `strm->adler = state->check = e;` at the epilogue tail (`e` a `u64`-valued call whose memory
effect is a read-only extension). -/
theorem ifm_vc_adler_check {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {m : Mem} {os : OSState} {k : ContPost} {e : CExpr}
    (hq : IfPostQ ctx rv m os)
    (he : ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ (bv : BitVec 64) (t : CTy) (m' : Mem), ROExt m m' → K (.int .u64 bv) t (ifTailSt ctx rv m' os) [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv (ifTailSt ctx rv m os) [] [] e K)
    (hk : ∀ m', IfPostQ ctx rv m' os → k.normal (ifTailSt ctx rv m' os)) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k (ifTailSt ctx rv m os)
      (.expr (.assign .eq (.arrow (.var "strm") "adler") (.assign .eq (.arrow (.var "state") "check") e))) := by
  have hlu_st : (mkIfRegs ctx (tailRegs rv)).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_strm : (mkIfRegs ctx (tailRegs rv)).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hfl_ad' : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "adler" =
      some (96, .typedef "uLong" (.int .u64)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "adler" = some _)
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  unfold ifTailSt at he hk ⊢
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [vcExprL_arrow_mk, vcExprR_var_mk, hlu_strm, hlu_st, vcVarCont_some,
    vcExprR_assign_arrow_mk, infStatePtrTy, strmParamTy, CTy.decay, CTy.unqual,
    hfl_ad', hfl_ck, isAggTy, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine he _ (fun bv_ad t m7 hro7 => ?_)
  have hq7 := hq.step_ro hro7
  unfold vcAssignPlaceFinish
  obtain ⟨stblk, hstb, _⟩ := hq7.stm
  refine ⟨⟨stblk, hstb⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine cast (Zlib.Proof.Infback.vcCast_u64_id (m := m7) bv_ad).symm ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  rw [h40]
  have hsz8 : sizeofTy ctx.prog.tags (.int .u64) = 8 := sizeofTy_int _ _
  have hal8 : alignofTy ctx.prog.tags (.int .u64) = 8 := alignofTy_int _ _
  obtain ⟨m8, hwr, hrd8, hmut8⟩ := writeVal_st_scalar (m := m7) hq7.stm 40 (.int .u64)
    (.int .u64 bv_ad) (by rw [hsz8]; decide) (by rw [hal8]; exact Nat.dvd_refl 8) (by rw [hal8]) rfl ⟨_, rfl⟩
  rw [hsz8] at hmut8
  change Sem.writeVal m7 ctx.iw.stBid (Int64.ofNat 40) (.int .u64) (.int .u64 bv_ad) = some m8 at hwr
  rw [hwr]
  try dsimp only
  have hck8 : ∃ c, readNatField? ctx.prog.tags m8 (.ptr ctx.iw.stBid 0) "inflate_state" "check" = some c := by
    refine ⟨bv_ad.toNat, ?_⟩
    unfold readNatField?
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "check")]
    dsimp only
    erw [hrd8]; simp only [IntKind.signed]; simp
    all_goals rfl
  have htot8 : ∃ t, readNatField? ctx.prog.tags m8 (.ptr ctx.iw.stBid 0) "inflate_state" "total" = some t := by
    obtain ⟨stb7, hstb7, _, _, hsz7, _⟩ := hq7.inv.1
    rcases hq7.inv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨t, ht⟩, _⟩
    exact ⟨t, (ctx.st_readNat_pres hmut8 ⟨stb7, hstb7, hsz7⟩ (by zlib_schema_field_tac)
      (Or.inr (by decide))).trans ht⟩
  have hq8 := hq7.step_st hmut8 (Nat.le_refl _) (by omega) hck8 htot8
  obtain ⟨sblk, hsb, hsp, h0, hsize⟩ := ifq_sb_bounds hq8.frame
  obtain ⟨sblk', hsb', hal1⟩ := hq8.sbal
  rw [hsb] at hsb'; cases hsb'
  refine ⟨⟨sblk, hsb⟩, fun p hp => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact Or.inl (fun h => ctx.sb_ne_st h.symm)
  try dsimp only [Sem.assignOpToBin?]
  unfold vcCast
  rw [vcPureCast_uLong_self bv_ad]
  dsimp only
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  have hszl := sblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have ho : (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))).toInt = ctx.soff.toInt + 96 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hszU : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have halU : alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  have hin : Mem.inBounds sblk (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true := by
    rw [inBounds_iff, ho, hszU]; omega
  have halg : Mem.isAligned sblk (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true := by
    rw [halU]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    omega
  obtain ⟨m9, hwr9, hrd9, hmut9⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))) (ty := .typedef "uLong" (.int .u64))
      (v := .int .u64 bv_ad) hsb hsp hin halg rfl (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
  have htn : (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 96 := by rw [ho]; omega
  rw [htn, hszU] at hmut9
  rw [hwr9]
  refine hk m9 (hq8.step_sbHi hmut9 (by omega) (by omega) (fun h0' => ?_))
  have h8u : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := hszU
  have h4i : sizeofTy ctx.prog.tags (.int .i32) = 4 := sizeofTy_int _ _
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, _, ⟨d, hd⟩⟩ := hq8.acc h0'
  have Rti := ctx.strm_field_pres (fld := "total_in")
    (fd := ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩) hsb h0 hsize hmut9
    (by rw [h8u]; decide) (Or.inr (by dsimp only; rw [h8u]; omega))
  have Rto := ctx.strm_field_pres (fld := "total_out")
    (fd := ⟨"total_out", 40, .typedef "uLong" (.int .u64), 8, 8⟩) hsb h0 hsize hmut9
    (by rw [h8u]; decide) (Or.inr (by dsimp only; rw [h8u]; omega))
  have Rdt := ctx.strm_field_pres (fld := "data_type")
    (fd := ⟨"data_type", 88, .int .i32, 4, 4⟩) hsb h0 hsize hmut9
    (by rw [h4i]; decide) (Or.inr (by dsimp only; rw [h4i]; omega))
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨bv_ad.toNat, ?_⟩, ⟨d, ?_⟩⟩
  · unfold readNatField? at ha ⊢; rw [Rti]; exact ha
  · unfold readNatField? at hb ⊢; rw [Rto]; exact hb
  · unfold readNatField?
    rw [readField?_strm_eq (ctx := ctx) (fld := "adler")]
    dsimp only
    erw [hrd9]; simp only [IntKind.signed]; simp
    all_goals rfl
  · unfold readIntField? at hd ⊢; rw [Rdt]; exact hd

/-- `strm->next_out - out` at the tail: a pointer to the `out` bytes produced since the last
`out` reset. -/
theorem ifm_vc_nextout_sub {ctx : IfCtx} {contracts : ContractEnv} {rv : IfRegs} {m : Mem} {os : OSState}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hq : IfPostQ ctx rv m os) (hle : rv.left ≤ rv.out) (hout : rv.out ≤ ctx.availOut0)
    (ho32 : ctx.availOut0 < 2 ^ 32) (hpos : 0 < rv.out - rv.left)
    (hk : ∀ ob q, Readable m (.ptr ob q) (rv.out - rv.left) →
      K (.ptr ob q) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) (ifTailSt ctx rv m os) [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv (ifTailSt ctx rv m os) [] []
      (.paren (.binary .sub (.arrow (.var "strm") "next_out") (.var "out"))) K := by
  have hfl_no : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_out" =
      some (24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_out" = some _)
  have hlu_strm : (mkIfRegs ctx (tailRegs rv)).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hlu_o : (mkIfRegs ctx (tailRegs rv)).lookup "out" =
      some (.int .u32 (BitVec.ofNat 32 (rv.out - rv.left)), .int .u32) := rfl
  obtain ⟨sblk, hsb, _⟩ := ifq_sb_bounds hq.frame
  have hrno : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((24 : Nat) : Int)))
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some rv.put := by
    have h := hq.rno
    rw [readField?_strm_eq (ctx := ctx) (fld := "next_out")] at h
    exact h
  obtain ⟨hlA, hput, _, hrdO⟩ := hq.ob
  have hlt : rv.left < ctx.availOut0 := by omega
  rcases hput with ⟨hl, _⟩ | ⟨ob, oo, hno, hput⟩
  · omega
  rcases hrdO with h0 | hrdO
  · omega
  rw [hno] at hrdO
  rw [hput] at hrno
  unfold ifTailSt
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_strm, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl_no]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrno]
  refine ⟨rfl, ⟨sblk, hsb⟩, ?_, ?_⟩
  · intro _ hp; simp at hp
  try dsimp only
  rw [vcExprR_var_mk, hlu_o, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay]
  erw [ifm_vcBinary_ptr_sub_int]
  obtain ⟨_, _, oblk, hp, hbk, hin, hby⟩ := hrdO
  cases hp
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have hs := oblk.sizeLt
  rw [ptrDiffLimit_val] at hs
  have hoo : (Int64.ofInt (oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int))).toInt =
      oo.toInt + (ctx.availOut0 - rv.left : Nat) := int64_ofInt_toInt (by omega) (by omega)
  have ho32' : (BitVec.ofNat 32 (rv.out - rv.left)).toNat = rv.out - rv.left := by
    rw [BitVec.toNat_ofNat]; omega
  have hpa : Sem.applyBinary zlibPointerConfig ctx.prog.tags m .sub
      (.ptr ob (Int64.ofInt (oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int))))
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
      (.int .u32 (BitVec.ofNat 32 (rv.out - rv.left))) (.int .u32) =
      some (.ptr ob (Int64.ofInt (oo.toInt + ((ctx.availOut0 - rv.out : Nat) : Int))),
        .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) := by
    unfold Sem.applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, Bool.and_false, Bool.false_eq_true]
    have hv : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 (rv.out - rv.left))) =
        some (.u32, ((rv.out - rv.left : Nat) : Int)) := by
      simp [Sem.valAsInt?, IntKind.signed]
      change ((BitVec.ofNat 32 (rv.out - rv.left)).toNat : Int) = ((rv.out - rv.left : Nat) : Int)
      rw [ho32']
    rw [hv]
    dsimp only
    have hsz1 : sizeofTy ctx.prog.tags (.typedef "Bytef" (.typedef "Byte" (.int .u8))) = 1 := by
      rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
    rw [ifm_evalPtrAdd_u8 hsz1 hbk (by have := hoo; omega) (by have := hoo; omega)]
    have : oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int) + -((rv.out - rv.left : Nat) : Int) =
        oo.toInt + ((ctx.availOut0 - rv.out : Nat) : Int) := by omega
    rw [hoo, this]; rfl
  erw [hpa]
  refine hk _ _ ?_
  exact ifm_readable_sub ⟨ob, oo, oblk, rfl, hbk, hin, hby⟩ (k := ctx.availOut0 - rv.out)
    (n' := rv.out - rv.left) (by omega)

private theorem ifm_baseEnv_none (ctx : IfCtx) (name : String) (hne : name ≠ "order")
    (hg : ctx.gEnv.lookup name = none) : ctx.baseEnv.lookup name = none := by
  simp only [IfCtx.baseEnv, List.cons_append, List.nil_append]
  rw [lookup_cons_ne _ hne]
  exact hg

private theorem ifm_readable_mono {m : Mem} {p : Val} {n1 n2 : Nat} (h : Readable m p n1) (hle : n2 ≤ n1) :
    Readable m p n2 := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  obtain ⟨h0, hl⟩ := inBounds_iff.mp hin
  exact ⟨b, off, blk, hp, hb, inBounds_iff.mpr ⟨h0, by omega⟩, fun i hi => hby i (by omega)⟩

/-- A call-contract entry of `contracts` matching `sp` (shape of the header agent's `HdCallC`). -/
def IfmCallC (contracts : ContractEnv) (st : Bool) (sym : String) (sp : CallContract) : Prop :=
  ∃ c, contracts sym = some c ∧ c.sym = sp.sym ∧ c.retTy = sp.retTy ∧ c.paramTys = sp.paramTys ∧
    c.variadic = sp.variadic ∧
    (∀ m os args, (st = true → os.readBudget.isSome = true) → sp.pre m os args → c.pre m os args) ∧
    c.post = sp.post

private theorem ifm_check_rd {ctx : IfCtx} {m : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) :
    ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 40) (.int .u64) = some (.int .u64 bv) := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨c, hc⟩, _⟩
  unfold readNatField? at hc
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "check")] at hc
  dsimp only at hc
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 40) (.int .u64) with
  | none => rw [hv] at hc; simp at hc
  | some v =>
    obtain ⟨bv, rfl⟩ := readVal_int_shape hv
    exact ⟨bv, rfl⟩

set_option linter.unusedSimpArgs false in
/-- `crc32(state->check, strm->next_out - out, out)` at the tail with `out ≠ 0`. -/
theorem ifm_vc_crc32_out {ctx : IfCtx} {contracts : ContractEnv} {st : Bool}
    {rv : IfRegs} {m : Mem} {os : OSState}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hcc : IfmCallC contracts st "crc32" (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract)
    (hbud : st = true → ctx.osIn.readBudget.isSome = true)
    (hq : IfPostQ ctx rv m os) (hle : rv.left ≤ rv.out) (hout : rv.out ≤ ctx.availOut0)
    (ho32 : ctx.availOut0 < 2 ^ 32) (hpos : 0 < rv.out - rv.left)
    (hk : ∀ (bv : BitVec 64) (t : CTy) (m' : Mem), ROExt m m' → K (.int .u64 bv) t (ifTailSt ctx rv m' os) [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv (ifTailSt ctx rv m os) [] []
      (ifmUpdCall "crc32") K := by
  have hlu_st : (mkIfRegs ctx (tailRegs rv)).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_out : (mkIfRegs ctx (tailRegs rv)).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.out - rv.left)), .int .u32) := rfl
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have hlu_cr : (mkIfRegs ctx (tailRegs rv)).lookup "crc32" = none := rfl
  have hstk_cr : ctx.stkEnv.lookup "crc32" = none := rfl
  have hbe_cr : ctx.baseEnv.lookup "crc32" = none :=
    ifm_baseEnv_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ crc32_not_global)
  have hen_cr : Sem.enumConst? ctx.prog.tags "crc32" = none := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_none_of_not_mem crc32_not_enum
  have hpr_cr := Zlib.Proof.prog_fnProtos_crc32 ctx.h.base
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  obtain ⟨ck, hrdck⟩ := ifm_check_rd hq.inv
  obtain ⟨stblk, hstb, _⟩ := hq.stm
  obtain ⟨cX, hluX, hsX, hrX, hpX, hvX, hpreX, hpostX⟩ := hcc
  have hos0X : os = ctx.osIn := hq.frame.os_eq
  have hq' := hq
  unfold ifmUpdCall ifTailSt
  rw [vcExprR_call_mk]
  simp only [vcExprR_var_mk, hlu_cr, vcVarCont_none, hstk_cr, hbe_cr, hen_cr, hpr_cr, CTy.unqual, hluX]
  refine ⟨(by rw [hsX]; rfl), (by rw [hrX]; rfl), (by rw [hpX]; rfl), (by rw [hvX]; rfl), ?_⟩
  unfold vcCallArgs
  simp only [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some, infStatePtrTy, CTy.decay,
    CTy.unqual, hfl_ck, vcReadHeapPlace, h40, hrdck]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  unfold vcCallArgs
  refine ifm_vc_nextout_sub hq' hle hout ho32 hpos (fun ob q hrd => ?_)
  unfold ifTailSt vcCallArgs
  simp only [vcExprR_var_mk, hlu_out, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hco : Sem.coerceCallArgs m
      [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       .typedef "uInt" (.int .u32)] false
      [(.int .u64 ck, .int .u64), (.ptr ob q, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.out - rv.left)), .int .u32)] =
      some [.int .u64 ck, .ptr ob q, .int .u32 (BitVec.ofNat 32 (rv.out - rv.left))] := by
    have e1 : (Val.int .u64 (BitVec.ofNat IntKind.u64.bits ck.toNat)) = Val.int .u64 ck :=
      congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt ck.isLt)))
    have e2 : Val.int .u32 (BitVec.ofNat IntKind.u32.bits (BitVec.ofNat 32 (rv.out - rv.left)).toNat) =
        Val.int .u32 (BitVec.ofNat 32 (rv.out - rv.left)) :=
      congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans
        (Nat.mod_eq_of_lt (BitVec.ofNat 32 (rv.out - rv.left)).isLt)))
    have e3 : Val.int .u32 (BitVec.ofInt IntKind.u32.bits (((rv.out - rv.left : Nat) : Int) % 2 ^ IntKind.u32.bits)) =
        Val.int .u32 (BitVec.ofNat 32 (rv.out - rv.left)) := by
      show Val.int .u32 (BitVec.ofInt 32 (((rv.out - rv.left : Nat) : Int) % 2 ^ 32)) = _
      rw [Int.emod_eq_of_lt (by omega) (by omega), BitVec.ofInt_natCast]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed]
    first | exact ⟨e1, e2⟩ | exact ⟨e1, e3⟩ | exact e1 | exact e3 | rfl
  rw [hpX, hvX]
  erw [hco]
  dsimp only
  have hnn : (BitVec.ofNat 32 (rv.out - rv.left)).toNat = rv.out - rv.left := by
    rw [BitVec.toNat_ofNat]; omega
  refine ⟨hpreX _ _ _ (fun hs => by rw [hos0X]; exact hbud hs) (crc32Pre_of_baseInv ctx.h.base hq.frame.libOk.2.2 (Or.inr ⟨_, _, rfl⟩) (Or.inr (Or.inr (by rw [hnn]; exact hrd)))), ?_⟩
  intro rv_cr m7 os7 hpoX
  rw [hpostX] at hpoX
  obtain ⟨rfl, hro7, bv_cr, rfl⟩ := hpoX
  exact hk _ _ _ hro7

set_option linter.unusedSimpArgs false in
/-- `adler32(state->check, strm->next_out - out, out)` at the tail with `out ≠ 0`. -/
theorem ifm_vc_adler32_out {ctx : IfCtx} {contracts : ContractEnv} {st : Bool}
    {rv : IfRegs} {m : Mem} {os : OSState}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hcc : IfmCallC contracts st "adler32" (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract)
    (hbud : st = true → ctx.osIn.readBudget.isSome = true)
    (hq : IfPostQ ctx rv m os) (hle : rv.left ≤ rv.out) (hout : rv.out ≤ ctx.availOut0)
    (ho32 : ctx.availOut0 < 2 ^ 32) (hpos : 0 < rv.out - rv.left)
    (hk : ∀ (bv : BitVec 64) (t : CTy) (m' : Mem), ROExt m m' → K (.int .u64 bv) t (ifTailSt ctx rv m' os) [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv (ifTailSt ctx rv m os) [] []
      (ifmUpdCall "adler32") K := by
  have hlu_st : (mkIfRegs ctx (tailRegs rv)).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_out : (mkIfRegs ctx (tailRegs rv)).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.out - rv.left)), .int .u32) := rfl
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have hlu_cr : (mkIfRegs ctx (tailRegs rv)).lookup "adler32" = none := rfl
  have hstk_cr : ctx.stkEnv.lookup "adler32" = none := rfl
  have hbe_cr : ctx.baseEnv.lookup "adler32" = none :=
    ifm_baseEnv_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ adler32_not_global)
  have hen_cr : Sem.enumConst? ctx.prog.tags "adler32" = none := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_none_of_not_mem adler32_not_enum
  have hpr_cr := Zlib.Proof.prog_fnProtos_adler32 ctx.h.base
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  obtain ⟨ck, hrdck⟩ := ifm_check_rd hq.inv
  obtain ⟨stblk, hstb, _⟩ := hq.stm
  obtain ⟨cX, hluX, hsX, hrX, hpX, hvX, hpreX, hpostX⟩ := hcc
  have hos0X : os = ctx.osIn := hq.frame.os_eq
  have hq' := hq
  unfold ifmUpdCall ifTailSt
  rw [vcExprR_call_mk]
  simp only [vcExprR_var_mk, hlu_cr, vcVarCont_none, hstk_cr, hbe_cr, hen_cr, hpr_cr, CTy.unqual, hluX]
  refine ⟨(by rw [hsX]; rfl), (by rw [hrX]; rfl), (by rw [hpX]; rfl), (by rw [hvX]; rfl), ?_⟩
  unfold vcCallArgs
  simp only [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some, infStatePtrTy, CTy.decay,
    CTy.unqual, hfl_ck, vcReadHeapPlace, h40, hrdck]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  unfold vcCallArgs
  refine ifm_vc_nextout_sub hq' hle hout ho32 hpos (fun ob q hrd => ?_)
  unfold ifTailSt vcCallArgs
  simp only [vcExprR_var_mk, hlu_out, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hco : Sem.coerceCallArgs m
      [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       .typedef "uInt" (.int .u32)] false
      [(.int .u64 ck, .int .u64), (.ptr ob q, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.out - rv.left)), .int .u32)] =
      some [.int .u64 ck, .ptr ob q, .int .u32 (BitVec.ofNat 32 (rv.out - rv.left))] := by
    have e1 : (Val.int .u64 (BitVec.ofNat IntKind.u64.bits ck.toNat)) = Val.int .u64 ck :=
      congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt ck.isLt)))
    have e2 : Val.int .u32 (BitVec.ofNat IntKind.u32.bits (BitVec.ofNat 32 (rv.out - rv.left)).toNat) =
        Val.int .u32 (BitVec.ofNat 32 (rv.out - rv.left)) :=
      congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans
        (Nat.mod_eq_of_lt (BitVec.ofNat 32 (rv.out - rv.left)).isLt)))
    have e3 : Val.int .u32 (BitVec.ofInt IntKind.u32.bits (((rv.out - rv.left : Nat) : Int) % 2 ^ IntKind.u32.bits)) =
        Val.int .u32 (BitVec.ofNat 32 (rv.out - rv.left)) := by
      show Val.int .u32 (BitVec.ofInt 32 (((rv.out - rv.left : Nat) : Int) % 2 ^ 32)) = _
      rw [Int.emod_eq_of_lt (by omega) (by omega), BitVec.ofInt_natCast]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed]
    first | exact ⟨e1, e2⟩ | exact ⟨e1, e3⟩ | exact e1 | exact e3 | rfl
  rw [hpX, hvX]
  erw [hco]
  dsimp only
  have hnn : (BitVec.ofNat 32 (rv.out - rv.left)).toNat = rv.out - rv.left := by
    rw [BitVec.toNat_ofNat]; omega
  refine ⟨hpreX _ _ _ (fun hs => by rw [hos0X]; exact hbud hs) ⟨ck, .ptr ob q, BitVec.ofNat 32 (rv.out - rv.left), rfl, Or.inr ⟨_, _, rfl⟩, fun _ => ifm_readable_mono hrd hpos, fun _ => Or.inr (Or.inr (by rw [hnn]; exact hrd))⟩, ?_⟩
  intro rv_cr m7 os7 hpoX
  rw [hpostX] at hpoX
  obtain ⟨rfl, hro7, bv_cr, rfl⟩ := hpoX
  exact hk _ _ _ hro7

private theorem ifm_vcBinary_bitAnd_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .bitAnd (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K =
      ((vcIntBinOp .bitAnd .i32 a .i32 b).1 ∧
        K (vcIntBinOp .bitAnd .i32 a .i32 b).2.1 (vcIntBinOp .bitAnd .i32 a .i32 b).2.2) :=
  rfl

private theorem ifm_vcBranch_both {k : IntKind} {v : BitVec k.bits} {Kt Kf : Prop} (ht : Kt) (hf : Kf) :
    vcBranch (.int k v) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun _ => ht, fun _ => hf⟩

private theorem ifm_vcBranch_one {Kt Kf : Prop} (h : Kt) : vcBranch (.int .i32 1) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun _ => h, fun hn => absurd (by decide) hn⟩

private theorem ifm_vcBranch_zero {Kt Kf : Prop} (h : Kf) : vcBranch (.int .i32 0) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun hn => absurd rfl hn, fun _ => h⟩

private theorem ifm_vcBranch_u32 {b : Nat} {Kt Kf : Prop} (hb : b < 2 ^ 32) (ht : b ≠ 0 → Kt) (hf : b = 0 → Kf) :
    vcBranch (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) Kt Kf := by
  unfold vcBranch vcTruthy
  refine ⟨fun h => ht (fun h0 => h ?_), fun h => hf ?_⟩
  · subst h0; rfl
  · have : (BitVec.ofNat 32 b).toNat = 0 := by
      have h' : BitVec.ofNat IntKind.u32.bits b = 0 := by simpa using h
      exact congrArg BitVec.toNat h'
    rw [BitVec.toNat_ofNat] at this; omega

private theorem ifm_rd_wrap {ctx : IfCtx} {m : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) :
    ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 16) (.int .i32) = some (.int .i32 bv) := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, ⟨w, hw, _⟩, _⟩
  unfold readIntField? at hw
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "wrap")] at hw
  dsimp only at hw
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 16) (.int .i32) with
  | none => rw [hv] at hw; simp at hw
  | some v => obtain ⟨bv, rfl⟩ := readVal_int_shape hv; exact ⟨bv, rfl⟩

private theorem ifm_rd_flags {ctx : IfCtx} {m : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) :
    ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 28) (.int .i32) = some (.int .i32 bv) := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨w, hw⟩, _⟩
  unfold readIntField? at hw
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "flags")] at hw
  dsimp only at hw
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 28) (.int .i32) with
  | none => rw [hv] at hw; simp at hw
  | some v => obtain ⟨bv, rfl⟩ := readVal_int_shape hv; exact ⟨bv, rfl⟩

/-- Statement 31: `if ((state->wrap & 4) && out) strm->adler = state->check = UPDATE_CHECK(…);` -/
theorem ifm_vc_stmt31 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {st : Bool}
    {rv : IfRegs} {m : Mem} {os : OSState} {k : ContPost}
    (hcrc : IfmCallC contracts st "crc32" (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract)
    (hadl : IfmCallC contracts st "adler32" (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract)
    (hbud : st = true → ctx.osIn.readBudget.isSome = true)
    (hq : IfPostQ ctx rv m os) (hle : rv.left ≤ rv.out) (hout : rv.out ≤ ctx.availOut0)
    (ho32 : ctx.availOut0 < 2 ^ 32)
    (hk : ∀ m', IfPostQ ctx rv m' os → k.normal (ifTailSt ctx rv m' os)) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k (ifTailSt ctx rv m os)
      (.ifStmt ifmUpdC (.expr (.assign .eq (.arrow (.var "strm") "adler")
        (.assign .eq (.arrow (.var "state") "check") ifmUpdE))) none) := by
  have hnorm : k.normal (ifTailSt ctx rv m os) := hk m hq
  have hlu_st : (mkIfRegs ctx (tailRegs rv)).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_out : (mkIfRegs ctx (tailRegs rv)).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.out - rv.left)), .int .u32) := rfl
  have hfl_wr : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  obtain ⟨stblk, hstb, _⟩ := hq.stm
  obtain ⟨wv, hwv⟩ := ifm_rd_wrap hq.inv
  obtain ⟨fv, hfv⟩ := ifm_rd_flags hq.inv
  have hrdP : ∀ {s : SymState} {mv : List String} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
      {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop},
      isNonAggRvalTy ty = true → (∀ a n, ty.unqual ≠ .array a n) → (∃ blk, s.mem.blocks b = some blk) →
      Sem.readVal ctx.prog.tags s.mem b off ty = some v → K v ty.decay s mv [] →
      vcReadHeapPlace ctx.prog s mv [] b off ty K := by
    intro s mv b off ty v K hna hua hblk hrd hK
    unfold vcReadHeapPlace
    split
    · rename_i a n h; exact absurd h (hua a n)
    · exact ⟨hna, hblk, fun _ h => absurd h List.not_mem_nil, by rw [hrd]; exact hK⟩
  have hua : ∀ (k : IntKind) a n, (CTy.int k).unqual ≠ .array a n := fun _ _ _ h => by cases h
  have ho32' : rv.out - rv.left < 2 ^ 32 := by omega
  have hq' := hq
  unfold ifTailSt at hnorm ⊢
  rw [vcStmtGen_ifStmt_none_mk]
  unfold ifmUpdC
  rw [vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st,
    vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl_wr]
  try dsimp only
  rw [h16]
  refine hrdP rfl (hua _) ⟨stblk, hstb⟩ hwv ?_
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [ifm_vcBinary_bitAnd_i32]
  refine ⟨trivial, ifm_vcBranch_both ?_ (ifm_vcBranch_zero hnorm)⟩
  rw [vcExprR_var_mk, hlu_out, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  refine ifm_vcBranch_u32 ho32' (fun hne => ifm_vcBranch_one ?_) (fun _ => ifm_vcBranch_zero hnorm)
  have hpos : 0 < rv.out - rv.left := Nat.pos_of_ne_zero hne
  refine ifm_vc_adler_check hq' (fun K hK => ?_) hk
  unfold ifmUpdE ifTailSt
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl_fl]
  try dsimp only
  rw [h28]
  refine hrdP rfl (hua _) ⟨stblk, hstb⟩ hfv (ifm_vcBranch_both ?_ ?_)
  · exact ifm_vc_crc32_out hcrc hbud hq' hle hout ho32 hpos hK
  · exact ifm_vc_adler32_out hadl hbud hq' hle hout ho32 hpos hK

/-! ### Statement 32: `strm->data_type = …` -/

/-- `e` evaluates (without effects) at `S` to an `int` satisfying `P`. -/
def IfmEv (ctx : IfCtx) (contracts : ContractEnv) (S : SymState) (e : CExpr) (P : BitVec 32 → Prop) : Prop :=
  ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
    (∀ v, P v → K (.int .i32 v) (.int .i32) S [] []) →
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv S [] [] e K

private theorem ifm_rdP {ctx : IfCtx} {s : SymState} {mv : List String} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hna : isNonAggRvalTy ty = true) (hua : ∀ a n, ty.unqual ≠ .array a n) (hblk : ∃ blk, s.mem.blocks b = some blk)
    (hrd : Sem.readVal ctx.prog.tags s.mem b off ty = some v) (hK : K v ty.decay s mv []) :
    vcReadHeapPlace ctx.prog s mv [] b off ty K := by
  unfold vcReadHeapPlace
  split
  · rename_i a n h; exact absurd h (hua a n)
  · exact ⟨hna, hblk, fun _ h => absurd h List.not_mem_nil, by rw [hrd]; exact hK⟩

private theorem ifm_vcBinary_add_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K =
      ((vcIntBinOp .add .i32 a .i32 b).1 ∧
        K (vcIntBinOp .add .i32 a .i32 b).2.1 (vcIntBinOp .add .i32 a .i32 b).2.2) :=
  rfl

private theorem ifm_add_toInt (a b : BitVec 32)
    (hr : IntKind.i32.inRange (a.toInt + b.toInt) = true) :
    (BitVec.ofInt 32 a.toInt + BitVec.ofInt 32 b.toInt).toInt = a.toInt + b.toInt := by
  have e1 : IntKind.i32.minVal = -2147483648 := rfl
  have e2 : IntKind.i32.maxVal = 2147483647 := rfl
  simp only [IntKind.inRange, e1, e2, Bool.and_eq_true, decide_eq_true_eq] at hr
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem ifm_ev_add {ctx : IfCtx} {contracts : ContractEnv} {S : SymState} {e1 e2 : CExpr}
    {P1 P2 : BitVec 32 → Prop} (h1 : IfmEv ctx contracts S e1 P1) (h2 : IfmEv ctx contracts S e2 P2)
    (hr : ∀ a b, P1 a → P2 b → IntKind.i32.inRange (a.toInt + b.toInt) = true) :
    IfmEv ctx contracts S (.binary .add e1 e2)
      (fun c => ∃ a b, P1 a ∧ P2 b ∧ c.toInt = a.toInt + b.toInt) := by
  intro K hK
  rcases S with ⟨r, st, m, os⟩
  rw [vcExprR_binary_mk]
  refine h1 _ (fun a ha => h2 _ (fun b hb => ?_))
  erw [ifm_vcBinary_add_i32]
  refine ⟨fun _ => ?_, hK _ ⟨a, b, ha, hb, ifm_add_toInt a b (hr a b ha hb)⟩⟩
  show IntKind.i32.inRange (valIntNum .i32 (BitVec.ofInt 32 (valIntNum .i32 a)) +
    valIntNum .i32 (BitVec.ofInt 32 (valIntNum .i32 b))) = true
  have ea : valIntNum .i32 a = a.toInt := rfl
  have eb : valIntNum .i32 b = b.toInt := rfl
  rw [ea, eb, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  exact hr a b ha hb

private theorem ifm_rd_bits {ctx : IfCtx} {m : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) :
    ∃ bv : BitVec 32, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 104) (.int .u32) =
      some (.int .u32 bv) ∧ bv.toNat ≤ 39 := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, bi, _, _, _, _, _, _, _, _, _, _, _, _, _, hbi, hbile, _⟩, _⟩
  unfold readNatField? at hbi
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "bits")] at hbi
  dsimp only at hbi
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 104) (.int .u32) with
  | none => rw [hv] at hbi; simp at hbi
  | some v =>
    obtain ⟨bv, rfl⟩ := readVal_int_shape hv
    rw [hv] at hbi
    simp only [IntKind.signed] at hbi
    simp at hbi
    have hb : bv.toNat < 2 ^ 32 := bv.isLt
    have hg1 : (2 : Nat) ^ IntKind.u32.bits = 4294967296 := rfl
    have hg2 : ((2 : Nat) : Int) ^ IntKind.u32.bits = 4294967296 := by decide
    have hg3 : (2 : Int) ^ IntKind.u32.bits = 4294967296 := by decide
    refine ⟨bv, rfl, ?_⟩
    change @BitVec.toNat IntKind.u32.bits bv ≤ 39
    omega

private theorem ifm_rd_last {ctx : IfCtx} {m : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) :
    ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 12) (.int .i32) = some (.int .i32 bv) := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, ⟨w, hw⟩, _⟩
  unfold readIntField? at hw
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "last")] at hw
  dsimp only at hw
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 12) (.int .i32) with
  | none => rw [hv] at hw; simp at hw
  | some v => obtain ⟨bv, rfl⟩ := readVal_int_shape hv; exact ⟨bv, rfl⟩

private theorem ifm_rd_mode {ctx : IfCtx} {m : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) :
    ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 8) (.typedef "inflate_mode" (.int .u32)) =
      some (.int .u32 bv) := by
  rcases hinv with ⟨_, _, _, _, _, _, _, ⟨w, hw, _⟩, _⟩
  unfold readNatField? at hw
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "mode")] at hw
  dsimp only at hw
  have e : ∀ m', Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 8) (.typedef "inflate_mode" (.int .u32)) =
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 8) (.int .u32) := fun _ => rfl
  rw [e] at hw ⊢
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 8) (.int .u32) with
  | none => rw [hv] at hw; simp at hw
  | some v => obtain ⟨bv, rfl⟩ := readVal_int_shape hv; exact ⟨bv, rfl⟩

private theorem ifm_vcBinary_eq_mode {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.u32.bits) (b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.int .u32 a) (.int .u32) (.int .i32 b) (.int .i32) K =
      ((vcIntBinOp .eq .u32 a .i32 b).1 ∧
        K (vcIntBinOp .eq .u32 a .i32 b).2.1 (vcIntBinOp .eq .u32 a .i32 b).2.2) :=
  rfl

section dt
variable {ctx : IfCtx} {contracts : ContractEnv} {rv : IfRegs} {m : Mem} {os : OSState}

theorem ifm_ev_bits (hq : IfPostQ ctx rv m os) :
    IfmEv ctx contracts (ifTailSt ctx rv m os) (.cast (.int .i32) (.arrow (.var "state") "bits"))
      (fun v => 0 ≤ v.toInt ∧ v.toInt ≤ 39) := by
  intro K hK
  have hlu_st : (mkIfRegs ctx (tailRegs rv)).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "bits" = some (104, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _)
  have h104 : Int64.ofInt ((0 : Int64).toInt + (104 : Nat)) = Int64.ofNat 104 := rfl
  obtain ⟨stblk, hstb, _⟩ := hq.stm
  obtain ⟨bv, hrd, hle⟩ := ifm_rd_bits hq.inv
  unfold ifTailSt at hK ⊢
  rw [vcExprR_cast_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl]
  try dsimp only
  rw [h104]
  refine ifm_rdP rfl (fun _ _ h => by cases h) ⟨stblk, hstb⟩ hrd ?_
  change K (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv.toNat : Int))) (.int .i32) _ [] []
  refine hK _ ?_
  have := ifp_bits_cast hle
  change 0 ≤ (BitVec.ofInt 32 (bv.toNat : Int)).toInt ∧ (BitVec.ofInt 32 (bv.toNat : Int)).toInt ≤ 39
  rw [this]; omega

theorem ifm_ev_last (hq : IfPostQ ctx rv m os) :
    IfmEv ctx contracts (ifTailSt ctx rv m os) (.paren (.cond (.arrow (.var "state") "last") (.lit 64) (.lit 0)))
      (fun v => v.toInt = 0 ∨ v.toInt = 64) := by
  intro K hK
  have hlu_st : (mkIfRegs ctx (tailRegs rv)).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "last" = some (12, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "last" = some _)
  have h12 : Int64.ofInt ((0 : Int64).toInt + (12 : Nat)) = Int64.ofNat 12 := rfl
  obtain ⟨stblk, hstb, _⟩ := hq.stm
  obtain ⟨bv, hrd⟩ := ifm_rd_last hq.inv
  unfold ifTailSt at hK ⊢
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl]
  try dsimp only
  rw [h12]
  refine ifm_rdP rfl (fun _ _ h => by cases h) ⟨stblk, hstb⟩ hrd (ifm_vcBranch_both ?_ ?_)
  · rw [vcExprR_lit_mk]; exact hK _ (Or.inr (by decide))
  · rw [vcExprR_lit_mk]; exact hK _ (Or.inl (by decide))

theorem ifm_ev_modeEq (hq : IfPostQ ctx rv m os) {c : String} {cv : Nat} {L : Int}
    (hreg : (mkIfRegs ctx (tailRegs rv)).lookup c = none) (hstk : ctx.stkEnv.lookup c = none)
    (hbase : ctx.baseEnv.lookup c = none) (henum : Sem.enumConst? ctx.prog.tags c = some (cv : Int))
    (hL : (BitVec.ofInt 32 L).toInt = L) :
    IfmEv ctx contracts (ifTailSt ctx rv m os)
      (.paren (.cond (.binary .eq (.arrow (.var "state") "mode") (.var c)) (.lit L) (.lit 0)))
      (fun v => v.toInt = 0 ∨ v.toInt = L) := by
  intro K hK
  have hlu_st : (mkIfRegs ctx (tailRegs rv)).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = Int64.ofNat 8 := rfl
  obtain ⟨stblk, hstb, _⟩ := hq.stm
  obtain ⟨bv, hrd⟩ := ifm_rd_mode hq.inv
  unfold ifTailSt at hK ⊢
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st,
    vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl]
  try dsimp only
  rw [h8]
  refine ifm_rdP rfl (fun _ _ h => by cases h) ⟨stblk, hstb⟩ hrd ?_
  rw [vcExprR_var_mk, hreg, vcVarCont_none]
  simp only [hstk, hbase, henum]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [ifm_vcBinary_eq_mode]
  refine ⟨trivial, ifm_vcBranch_both ?_ ?_⟩
  · rw [vcExprR_lit_mk]; exact hK _ (Or.inr hL)
  · rw [vcExprR_lit_mk]; exact hK _ (Or.inl (by decide))

theorem ifm_eqraw (hq : IfPostQ ctx rv m os) {c : String} {cv : Nat}
    (hreg : (mkIfRegs ctx (tailRegs rv)).lookup c = none) (hstk : ctx.stkEnv.lookup c = none)
    (hbase : ctx.baseEnv.lookup c = none) (henum : Sem.enumConst? ctx.prog.tags c = some (cv : Int))
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hK : ∀ v : BitVec 32, K (.int .i32 v) (.int .i32) (ifTailSt ctx rv m os) [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv (ifTailSt ctx rv m os) [] []
      (.binary .eq (.arrow (.var "state") "mode") (.var c)) K := by
  have hlu_st : (mkIfRegs ctx (tailRegs rv)).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = Int64.ofNat 8 := rfl
  obtain ⟨stblk, hstb, _⟩ := hq.stm
  obtain ⟨bv, hrd⟩ := ifm_rd_mode hq.inv
  unfold ifTailSt at hK ⊢
  rw [vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl]
  try dsimp only
  rw [h8]
  refine ifm_rdP rfl (fun _ _ h => by cases h) ⟨stblk, hstb⟩ hrd ?_
  rw [vcExprR_var_mk, hreg, vcVarCont_none]
  simp only [hstk, hbase, henum]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [ifm_vcBinary_eq_mode]
  exact ⟨trivial, hK _⟩

theorem ifm_ev_lenCopy (hq : IfPostQ ctx rv m os) {c1 c2 : String} {v1 v2 : Nat}
    (hreg1 : (mkIfRegs ctx (tailRegs rv)).lookup c1 = none) (hstk1 : ctx.stkEnv.lookup c1 = none)
    (hbase1 : ctx.baseEnv.lookup c1 = none) (henum1 : Sem.enumConst? ctx.prog.tags c1 = some (v1 : Int))
    (hreg2 : (mkIfRegs ctx (tailRegs rv)).lookup c2 = none) (hstk2 : ctx.stkEnv.lookup c2 = none)
    (hbase2 : ctx.baseEnv.lookup c2 = none) (henum2 : Sem.enumConst? ctx.prog.tags c2 = some (v2 : Int)) :
    IfmEv ctx contracts (ifTailSt ctx rv m os)
      (.paren (.cond (.logOr (.binary .eq (.arrow (.var "state") "mode") (.var c1))
          (.binary .eq (.arrow (.var "state") "mode") (.var c2))) (.lit 256) (.lit 0)))
      (fun v => v.toInt = 0 ∨ v.toInt = 256) := by
  intro K hK
  have hbr : ∀ w : BitVec 32, vcBranch (.int .i32 w)
      (vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv (ifTailSt ctx rv m os) [] [] (.lit 256) K)
      (vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv (ifTailSt ctx rv m os) [] [] (.lit 0) K) := by
    intro w
    unfold ifTailSt at hK ⊢
    refine ifm_vcBranch_both ?_ ?_
    · rw [vcExprR_lit_mk]; exact hK _ (Or.inr (by decide))
    · rw [vcExprR_lit_mk]; exact hK _ (Or.inl (by decide))
  unfold ifTailSt at hbr ⊢
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_logOr_mk]
  refine ifm_eqraw hq hreg1 hstk1 hbase1 henum1 (fun w1 => ifm_vcBranch_both (hbr 1) ?_)
  exact ifm_eqraw hq hreg2 hstk2 hbase2 henum2 (fun w2 => ifm_vcBranch_both (hbr 1) (hbr 0))

private theorem ifm_i32_rng (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 1000) : IntKind.i32.inRange x = true := by
  have e1 : IntKind.i32.minVal = -2147483648 := rfl
  have e2 : IntKind.i32.maxVal = 2147483647 := rfl
  simp only [IntKind.inRange, e1, e2, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem ifm_ev_dataType (hq : IfPostQ ctx rv m os) :
    IfmEv ctx contracts (ifTailSt ctx rv m os) ifmDataTypeE (fun _ => True) := by
  have hb := ifm_ev_bits (contracts := contracts) hq
  have hl := ifm_ev_last (contracts := contracts) hq
  have hbT : ctx.baseEnv.lookup "TYPE" = none :=
    ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
  have hbL : ctx.baseEnv.lookup "LEN_" = none :=
    ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
  have hbC : ctx.baseEnv.lookup "COPY_" = none :=
    ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
  have heT : Sem.enumConst? ctx.prog.tags "TYPE" = some ((16191 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_TYPE
  have heL : Sem.enumConst? ctx.prog.tags "LEN_" = some ((16199 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_LEN_
  have heC : Sem.enumConst? ctx.prog.tags "COPY_" = some ((16194 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_COPY_
  have ht := ifm_ev_modeEq (contracts := contracts) hq (c := "TYPE") (L := 128) rfl rfl hbT heT (by decide)
  have hc := ifm_ev_lenCopy (contracts := contracts) hq (c1 := "LEN_") (c2 := "COPY_")
    rfl rfl hbL heL rfl rfl hbC heC
  have h1 := ifm_ev_add hb hl (fun a b ha hb' => ifm_i32_rng _ (by rcases hb' with h | h <;> omega)
    (by rcases hb' with h | h <;> omega))
  have h2 := ifm_ev_add h1 ht (fun a b ⟨a1, b1, ha1, hb1, hab⟩ hb' => ifm_i32_rng _
    (by rcases hb1 with h | h <;> rcases hb' with h' | h' <;> omega)
    (by rcases hb1 with h | h <;> rcases hb' with h' | h' <;> omega))
  have h3 := ifm_ev_add h2 hc (fun a b ⟨a1, b1, ⟨a2, b2, ha2, hb2, hab2⟩, hb1, hab⟩ hb' => ifm_i32_rng _
    (by rcases hb2 with h | h <;> rcases hb1 with h' | h' <;> rcases hb' with h'' | h'' <;> omega)
    (by rcases hb2 with h | h <;> rcases hb1 with h' | h' <;> rcases hb' with h'' | h'' <;> omega))
  intro K hK
  exact h3 K (fun v _ => hK v trivial)

end dt

/-- Statement 32: `strm->data_type = …;` -/
theorem ifm_vc_dataType {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {m : Mem} {os : OSState} {k : ContPost}
    (hq : IfPostQ ctx rv m os)
    (hk : ∀ m', IfPostQ ctx rv m' os → k.normal (ifTailSt ctx rv m' os)) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k (ifTailSt ctx rv m os)
      (.expr (.assign .eq (.arrow (.var "strm") "data_type") ifmDataTypeE)) := by
  have hEv := ifm_ev_dataType (contracts := contracts) hq
  have hlu_strm : (mkIfRegs ctx (tailRegs rv)).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hfl_dt : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "data_type" =
      some (88, .int .i32) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "data_type" = some _)
  obtain ⟨sblk, hsb, hsp, h0, hsize⟩ := ifq_sb_bounds hq.frame
  obtain ⟨sblk', hsb', hal1⟩ := hq.sbal
  rw [hsb] at hsb'; cases hsb'
  unfold ifTailSt at hk hEv ⊢
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [vcExprL_arrow_mk, vcExprR_var_mk, hlu_strm, vcVarCont_some,
    strmParamTy, CTy.decay, CTy.unqual, hfl_dt, isAggTy,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine hEv _ (fun v _ => ?_)
  unfold vcAssignPlaceFinish
  refine ⟨⟨sblk, hsb⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  rw [vcCast_i32_id]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hszl := sblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have ho : (Int64.ofInt (ctx.soff.toInt + ((88 : Nat) : Int))).toInt = ctx.soff.toInt + 88 :=
    int64_ofInt_toInt (by omega) (by omega)
  have h4 : sizeofTy ctx.prog.tags (.int .i32) = 4 := sizeofTy_int _ _
  have ha4 : alignofTy ctx.prog.tags (.int .i32) = 4 := alignofTy_int _ _
  have hin : Mem.inBounds sblk (Int64.ofInt (ctx.soff.toInt + ((88 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.int .i32)) = true := by
    rw [inBounds_iff, ho, h4]; omega
  have halg : Mem.isAligned sblk (Int64.ofInt (ctx.soff.toInt + ((88 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.int .i32)) = true := by
    rw [ha4]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    omega
  obtain ⟨m9, hwr9, hrd9, hmut9⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((88 : Nat) : Int))) (ty := .int .i32)
      (v := .int .i32 v) hsb hsp hin halg rfl ⟨_, rfl⟩
  have htn : (Int64.ofInt (ctx.soff.toInt + ((88 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 88 := by rw [ho]; omega
  rw [htn, h4] at hmut9
  rw [hwr9]
  refine hk m9 (hq.step_sbHi hmut9 (by omega) (by omega) (fun h0' => ?_))
  have h8u : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, _⟩ := hq.acc h0'
  have Rti := ctx.strm_field_pres (fld := "total_in")
    (fd := ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩) hsb h0 hsize hmut9
    (by rw [h8u]; decide) (Or.inr (by dsimp only; rw [h8u]; omega))
  have Rto := ctx.strm_field_pres (fld := "total_out")
    (fd := ⟨"total_out", 40, .typedef "uLong" (.int .u64), 8, 8⟩) hsb h0 hsize hmut9
    (by rw [h8u]; decide) (Or.inr (by dsimp only; rw [h8u]; omega))
  have Rad := ctx.strm_field_pres (fld := "adler")
    (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩) hsb h0 hsize hmut9
    (by rw [h8u]; decide) (Or.inl (by dsimp only; omega))
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨v.toInt, ?_⟩⟩
  · unfold readNatField? at ha ⊢; rw [Rti]; exact ha
  · unfold readNatField? at hb ⊢; rw [Rto]; exact hb
  · unfold readNatField? at hc ⊢; rw [Rad]; exact hc
  · unfold readIntField?
    rw [readField?_strm_eq (ctx := ctx) (fld := "data_type")]
    dsimp only
    erw [hrd9]
    try simp
    all_goals rfl

/-- `hvc` of `ifq_hmidQ`: statements 31..32 preserve `IfPostQ`. -/
theorem ifm_hvc {ctx : IfCtx} {strict : Bool} {kp : ContPost} {st : Bool}
    (hcrc : IfmCallC (ctx.contracts strict) st "crc32"
      (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract)
    (hadl : IfmCallC (ctx.contracts strict) st "adler32"
      (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract)
    (hbud : st = true → ctx.osIn.readBudget.isSome = true) :
    ∀ s rv sf sv (m : Mem) os', IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      IfPostQ ctx rv m os' →
      ∀ J : SymState → Prop, (∀ m'', IfPostQ ctx rv m'' os' → J (ifTailSt ctx rv m'' os')) →
        vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
          { ifLeaveK kp.onReturn with normal := J } (ifTailSt ctx rv m os') ((ifLeaveAnn.drop 7).take 2) := by
  intro s rv sf sv m os' hc _ hq J hJ
  rw [ifm_mid_eq]
  unfold ifTailSt
  rw [vcStmtListGen_cons_mk]
  refine ifm_vc_stmt31 hcrc hadl hbud hq hc.left_le hc.out_le hc.out_lt (fun m' hq' => ?_)
  show vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) _
    { regs := mkIfRegs ctx (tailRegs rv), stack := ctx.stkEnv, mem := m', os := os' } [_]
  rw [vcStmtListGen_singleton_mk]
  exact ifm_vc_dataType hq' (fun m'' hq'' => hJ m'' hq'')

theorem ifm_crcC (ctx : IfCtx) (strict : Bool) :
    IfmCallC (ctx.contracts strict) strict "crc32"
      (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract := by
  obtain ⟨c, h1, h2, h3, h4, h5, h6, h7⟩ := Zlib.Proof.Infback.contractsFor_lookup (strict := strict) ctx.specs_crc32
  exact ⟨c, h1, h2, h3, h4, h5, h6, h7⟩

theorem ifm_adlC (ctx : IfCtx) (strict : Bool) :
    IfmCallC (ctx.contracts strict) strict "adler32"
      (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract := by
  obtain ⟨c, h1, h2, h3, h4, h5, h6, h7⟩ := Zlib.Proof.Infback.contractsFor_lookup (strict := strict) ctx.specs_adler32
  exact ⟨c, h1, h2, h3, h4, h5, h6, h7⟩

end Zlib.Proof.InflateMain
