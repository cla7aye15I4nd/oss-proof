import Zlib.Proof.Deflate.WinHelpers

/-!
# Symbolic Heap Combinators & `read_buf` Sub-VC Lemmas (`Zlib.Proof.DeflateWinReadHelpers`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem vcCast_of_pure {m : Mem} {target : CTy} {v rv : Val} {K : Val → CTy → Prop}
    (hp : vcPureCast? target v = some rv) (hk : K rv target) :
    vcCast m target v K := by
  unfold vcCast; rw [hp]; exact hk

theorem vcPureCast_uLong_self (bv : BitVec IntKind.u64.bits) :
    vcPureCast? (.typedef "uLong" (.int .u64)) (.int .u64 bv) = some (.int .u64 bv) := by
  simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
    valIntNum, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem vcPureCast_u32_self (bv : BitVec IntKind.u32.bits) :
    vcPureCast? (.int .u32) (.int .u32 bv) = some (.int .u32 bv) := by
  simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
    valIntNum, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem fieldVals_set_ne_dw (vals : FieldVals) {k k' : String} (v : Val) (hne : k' ≠ k) :
    vals.set k v k' = vals k' := by
  unfold FieldVals.set; simp [hne]

macro "str_ne_tac" : tactic => `(tactic|
  (simp only [ne_eq, String.reduceEq, not_false_eq_true]))

macro "str_mem_tac" : tactic => `(tactic|
  (simp only [List.mem_cons, List.not_mem_nil, String.reduceEq,
     or_true, true_or, or_false, false_or, trivial]))

macro "str_not_mem_tac" : tactic => `(tactic|
  (simp only [List.mem_cons, List.not_mem_nil, String.reduceEq,
     or_self, or_false, false_or, not_false_eq_true]))

macro "not_mem_str_list_tac" : tactic => `(tactic|
  (simp only [allGlobalVarNames, allEnumConstNames, List.mem_cons, List.not_mem_nil,
     String.reduceEq, or_self, or_false, false_or, not_false_eq_true]))

theorem adler32_not_global : "adler32" ∉ allGlobalVarNames := by not_mem_str_list_tac
theorem adler32_not_enum : "adler32" ∉ allEnumConstNames := by not_mem_str_list_tac
theorem crc32_not_global : "crc32" ∉ allGlobalVarNames := by not_mem_str_list_tac
theorem crc32_not_enum : "crc32" ∉ allEnumConstNames := by not_mem_str_list_tac
theorem memcpy_not_global : "memcpy" ∉ allGlobalVarNames := by not_mem_str_list_tac
theorem memcpy_not_enum : "memcpy" ∉ allEnumConstNames := by not_mem_str_list_tac
theorem memset_not_global : "memset" ∉ allGlobalVarNames := by not_mem_str_list_tac
theorem memset_not_enum : "memset" ∉ allEnumConstNames := by not_mem_str_list_tac

macro "reg_lookup_tac" : tactic => `(tactic|
  (simp only [RegEnv.lookup_cons, RegEnv.lookup_nil, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; try rfl))

theorem sh1_vcExprDiscard_assign_arrow
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {op : AssignOp} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {rhs : CExpr} {b : BlockId} {off : Int64} {pty sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hx : s.regs.lookup x = some (.ptr b off, pty))
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hf : schema.field? fld = some fd)
    (hnotAgg : isAggTy fd.ty = false)
    (hrhs : vcExprR prog cfg contracts baseEnv s mv mh rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (off.toInt + fd.off)) fd.ty rval rty
        (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3)) :
    vcExprDiscard prog cfg contracts baseEnv s mv mh (.assign op (.arrow (.var x) fld) rhs) K :=
  vcExprDiscard_assign_arrow_var_structAt hx hpty hnmv hptr hu hs hf hnotAgg hrhs

theorem sh1_vcExprR_arrow
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {b : BlockId} {off : Int64} {pty sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hx : s.regs.lookup x = some (.ptr b off, pty))
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hf : schema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fld = some v)
    (hk : K v fd.ty.decay s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.arrow (.var x) fld) K :=
  vcExprR_arrow_var_structAt hx hpty hnmv hptr hu hs hf hnonAgg hmh hv hk

macro "sh1_write_lhs " sh:term : tactic => `(tactic| (
  apply sh1_vcExprDiscard_assign_arrow ($sh).sAt
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide))

macro "sh1_read_fld " sh:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow ($sh).sAt
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus vc_field_vals_tac))

macro "shb_write_lhs " shb:term : tactic => `(tactic| sh1_write_lhs ($shb).sh)
macro "shb_read_fld " shb:term : tactic => `(tactic| sh1_read_fld ($shb).sh)

theorem sh1_vc_assign_eq {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {mInit : Mem} {osInit : OSState}
    {b : BlockId} {addr off : Int64} {schema : StructSchema} {vals : FieldVals}
    {written : List String} {freed : BlockId → Prop}
    {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap1 prog.tags mInit osInit s.mem s.os b off schema vals written freed) (fld : String)
    (hf : schema.field? fld = some fd) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m', SymHeap1 prog.tags mInit osInit m' s.os b off schema (vals.set fld cv) (fld :: written) freed →
      (∀ x, x ≠ b → m'.blocks x = s.mem.blocks x) →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b addr fty rval rty K := by
  subst htyeq
  refine sh.sAt.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast; rw [hcast]
  exact ⟨ht, fun m' _ hs' hmut => hk m' (sh.step_writeField hf hs' hmut) hmut.2.1⟩

theorem shb_vc_assign_eq {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {mInit : Mem} {osInit : OSState}
    {b : BlockId} {addr off : Int64} {schema : StructSchema} {vals : FieldVals} {written : List String}
    {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (shb : SymHeap1B prog.tags mInit osInit s.mem s.os b off schema vals written) (fld : String)
    (hf : schema.field? fld = some fd) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m', SymHeap1B prog.tags mInit osInit m' s.os b off schema (vals.set fld cv) (fld :: written) →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b addr fty rval rty K :=
  SymHeap1B.vc_assign_eq shb fld hf htyeq haddr hnc hmh hcast ht hk

theorem sh1_vc_assign_compound {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState} {b : BlockId} {addr off : Int64}
    {schema : StructSchema} {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {fd : FieldDesc} {fty : CTy} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap1 prog.tags mInit osInit s.mem s.os b off schema vals written freed) (fld : String)
    (hbop : Sem.assignOpToBin? op = some bop) (hf : schema.field? fld = some fd)
    (htyeq : fd.ty = fty) (haddr : addr = Int64.ofInt (off.toInt + fd.off))
    (hnc : fd.ty.isConst = false) (hv : vals fld = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ => ValScalarTyped fd.ty cv ∧
        ∀ m', SymHeap1 prog.tags mInit osInit m' s.os b off schema (vals.set fld cv) (fld :: written) freed →
          K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
            ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b addr fty rval rty K :=
  sh.vc_assign_compound fld hbop hf htyeq haddr hnc hv hmh hbin

macro "shb_eq_step " shb:ident " , " fld:term : tactic => `(tactic| (
  apply shb_vc_assign_eq $shb $fld
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (first | symheap_mh_tac | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp; rcases _hp with rfl; right; decide))
  focus (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  focus (simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro)
  clear $shb; intro m_cur $shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]))

theorem sh1_step_roExt {tags : TypeEnv} {mInit m m' : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed)
    (hro : ROExt m m') :
    SymHeap1 tags mInit osInit m' os b off schema vals written freed := by
  have hb_eq : m'.blocks b = m.blocks b := hro.2.1 b sh.sAt.lt_nextBlock
  exact ⟨sh.eff.step_roExt_gen hro, sh.notFreed, sh.sAt.of_blocks_eq hb_eq,
    fun f hf hnw => (readVal_eq_of_blocks_eq tags hb_eq _ _).trans (sh.unchanged f hf hnw)⟩

def readBufAnn : AnnStmt :=
  annotateCStmt {} deflateTU_fn_read_buf.body

theorem readBufAnn_erase :
    readBufAnn.erase = deflateTU_fn_read_buf.body :=
  erase_annotateCStmt {} deflateTU_fn_read_buf.body

def crc32ProtoParamTys : List CTy :=
  [.typedef "uLong" (.int .u64),
   .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
   .typedef "uInt" (.int .u32)]

private theorem coerceCallArgs_crc32Proto (m : Mem) (argVals : List (Val × CTy)) :
    Sem.coerceCallArgs m crc32ProtoParamTys false argVals =
      Sem.coerceCallArgs m (Zlib.Crc32.crc32TU_fn_crc32.params.map (·.ty)) false argVals := by
  rcases argVals with _ | ⟨⟨v0, _⟩, _ | ⟨⟨v1, _⟩, _ | ⟨⟨v2, _⟩, _ | _⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · cases v1 <;> rfl
  · rfl

private theorem crc32Proto_sound {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop},
      Sem.stepDet prog zlibPointerConfig s = some (.callFn "crc32" fnTy argVals fs ctx env blks m os k) →
      fnTy.unqual = .fnPtr Zlib.Crc32.crc32TU_fn_crc32.retTy ptys false →
      ptys.map Sem.dispatchParameter = crc32ProtoParamTys.map Sem.dispatchParameter →
      Sem.coerceCallArgs m crc32ProtoParamTys false argVals = some args →
      (crc32_vcTermSpec (ext := ext) hlib).pre m os args →
      (∀ rv m' os', (crc32_vcTermSpec (ext := ext) hlib).post m os args rv m' os' →
        WPTerm prog zlibPointerConfig ext Q
          (.running (.expr (.ret (.rval rv Zlib.Crc32.crc32TU_fn_crc32.retTy) fs) ctx []) env blks m' os' k)) →
      WPTerm prog zlibPointerConfig ext Q s := by
  intro s fnTy ptys argVals args fs ctx env blks m os k Q hd shape params hco hpre hcont
  have hsig : internalCallCompatible fnTy Zlib.Crc32.crc32TU_fn_crc32 = true :=
    internalCallCompatible_of_callTypes shape params rfl
  have hco0 := (coerceCallArgs_crc32Proto m argVals).symm.trans hco
  have hsimp : ∀ p ∈ Zlib.Crc32.crc32TU_fn_crc32.params, IsSimpleParamTy p.ty := fun p hp => by
    simp only [Zlib.Crc32.crc32TU_fn_crc32, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual]
  exact (crc32_spec ext hlib).to_callWPTermSpec.call hd (prog_fns_crc32 hlib) rfl rfl hco0 hpre hsimp hcont

private theorem crc32Proto_sound_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop} {R : RunState → Prop},
      Sem.stepDet prog zlibPointerConfig s = some (.callFn "crc32" fnTy argVals fs ctx env blks m os k) →
      fnTy.unqual = .fnPtr Zlib.Crc32.crc32TU_fn_crc32.retTy ptys false →
      ptys.map Sem.dispatchParameter = crc32ProtoParamTys.map Sem.dispatchParameter →
      Sem.coerceCallArgs m crc32ProtoParamTys false argVals = some args →
      (crc32_vcTermSpec (ext := ext) hlib).pre m os args →
      (∀ rv m' os', (crc32_vcTermSpec (ext := ext) hlib).post m os args rv m' os' →
        SafeUntil prog zlibPointerConfig ext Q R
          (.running (.expr (.ret (.rval rv Zlib.Crc32.crc32TU_fn_crc32.retTy) fs) ctx []) env blks m' os' k)) →
      SafeUntil prog zlibPointerConfig ext Q R s := by
  intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd shape params hco hpre hcont
  have hsig : internalCallCompatible fnTy Zlib.Crc32.crc32TU_fn_crc32 = true :=
    internalCallCompatible_of_callTypes shape params rfl
  let fn := Zlib.Crc32.crc32TU_fn_crc32
  have hfn : prog.fns fn.name = some fn := prog_fns_crc32 hlib
  have hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true := fun p hp =>
    isScalarPlaceTy_of_isSimpleParamTy (by
      simp only [fn, Zlib.Crc32.crc32TU_fn_crc32, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
  have hco0 := (coerceCallArgs_crc32Proto m argVals).symm.trans hco
  obtain ⟨hlen, hvt⟩ := coerceCallArgs_scalar hsc hco0
  simp only [fn, Zlib.Crc32.crc32TU_fn_crc32, Bool.false_eq_true, ↓reduceIte] at hlen
  have htake : List.take fn.params.length args = args := by
    dsimp only [fn, Zlib.Crc32.crc32TU_fn_crc32]
    exact List.take_of_length_le (by omega)
  have hr_init := Refines.init prog.tags (prog.fnStatics fn.name ++ prog.globalEnv) m os
  obtain ⟨cEnv0, cBlks0, cm0', hpush0⟩ := pushCallParams_exists_of_scalar prog.tags
    (prog.fnStatics fn.name ++ prog.globalEnv) []
    { regs := [], stack := [], mem := m, os := os }
    (prog.fnStatics fn.name ++ prog.globalEnv) [] m 0 hr_init rfl
    (fn.params.zip (args.take fn.params.length)) hvt
  refine SafeUntil.of_call_internal hd hfn hsig hco0 ⟨cEnv0, cBlks0, cm0', hpush0⟩
    fun baseAddr callEnv callBlks m1 hpush => ?_
  rw [htake] at hpush
  have ht_bot : WPTerm prog zlibPointerConfig ext
      (fun ret m' os' => (crc32_vcTermSpec (ext := ext) hlib).post m os args ret m' os')
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame [] [] fn.retTy fn.body [] .returnVal (.stop fn.retTy))) := by
    refine (crc32_spec ext hlib).to_callWPTermSpec args [] [] m m1 os baseAddr callEnv callBlks
      [] .returnVal (.stop fn.retTy) _ hpre hlen hpush ?_
    rintro ret m' os' ⟨hos, hro, bv, rfl⟩
    have hdet : Sem.stepDet prog zlibPointerConfig
        (.running (.expr (.ret (.rval (.int .u64 bv) fn.retTy) []) .returnVal [])
          [] [] m' os' (.stop fn.retTy)) =
        some (.next (.returned (.int .u64 bv) m' os')) := by
      have h64 : BitVec.ofInt 64 (bv.toNat : Int) = bv := by
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq bv
      unfold Sem.stepDet
      simp only [fn, Zlib.Crc32.crc32TU_fn_crc32, Sem.Cont.topRetTy, Sem.unwindReturn, Sem.castVal,
        CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits,
        Bool.false_eq_true, ↓reduceIte, Option.map, h64, freeStack_nil]
    exact WPTerm.of_det hdet (.returned ⟨hos, hro, bv, rfl⟩)
  exact wpTerm_runStateLift_safeUntil (env := env) (blks := blks) (rt := fn.retTy)
    (fnBody := fn.body) (fs := fs) (ctx := ctx) (k := k)
    (by intro hv; simp [fn, Zlib.Crc32.crc32TU_fn_crc32, CTy.isVoid, CTy.unqual] at hv)
    rfl
    ht_bot (RunStateLift.inside ContLift.base) hcont

def crc32ProtoCallSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    CallSpec prog zlibPointerConfig ext :=
  let base := crc32_vcTermSpec (ext := ext) hlib
  { sym := "crc32"
    paramTys := crc32ProtoParamTys
    retTy := Zlib.Crc32.crc32TU_fn_crc32.retTy
    variadic := false
    pre := base.pre
    post := base.post
    pre_mono := base.pre_mono
    post_stack := base.post_stack
    post_drop := base.post_drop
    sound := crc32Proto_sound hlib
    sound_safe := crc32Proto_sound_safe hlib }

def readBufSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
        (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)))
      (adler32_vcTermSpec h.base))
    (crc32ProtoCallSpec h.base)

theorem vcExprR_strm_state_wrap {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {s : SymState}
    {sb stBid : BlockId} {soff : Int64} {vals_s : FieldVals} {wrap : Int}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hok_d : StructLayoutOK prog.tags internalStateSchema)
    (hs_strm : StructAt prog.tags s.mem sb soff zStreamSchema true vals_s)
    (hr_strm : s.regs.lookup "strm" =
      some (.ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))))
    (hv_st : vals_s "state" = some (.ptr stBid 0))
    (hst_some : ∃ stblk, s.mem.blocks stBid = some stblk)
    (hwrap_rf : readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "wrap" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits wrap)))
    (hk : K (.int .i32 (BitVec.ofInt IntKind.i32.bits wrap)) (.int .i32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.arrow (.arrow (.var "strm") "state") "wrap") K := by
  have hfl_wrap : fieldLayout? prog.tags (.structTy "internal_state") "wrap" = some (48, .int .i32) :=
    hok_d.fieldLayoutSome ⟨"wrap", 48, .int .i32, 4, 4⟩
      (StructSchema.field?_mem (fld := "wrap") (by deflate_schema_field_tac)).1
  have hwrap_rv : Sem.readVal prog.tags s.mem stBid 48 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits wrap)) := by
    unfold readField? at hwrap_rf
    rw [hfl_wrap] at hwrap_rf
    simpa [bind, Option.bind] using hwrap_rf
  unfold vcExprR
  refine vcExprR_arrow_var_structAt hr_strm (by decide) (by decide) rfl rfl hs_strm
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_st) ?_
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_wrap]; dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy]
  rw [show Int64.ofInt ((0 : Int64).toInt + (48 : Nat)) = 48 from rfl, hwrap_rv]
  exact ⟨rfl, hst_some, (fun _ hp => by cases hp), hk⟩

/-- Step the conditional `wrap == 1` (`adler32`) / `wrap == 2` (`crc32`) checksum update in `read_buf`. -/
theorem readBuf_checksum_branch {prog : Prog} {gEnv : Env} {m0 m m2 : Mem}
    {os0 os : OSState} {contracts : ContractEnv}
    {sb bb stBid : BlockId} {soff boff : Int64} {r : BitVec IntKind.u32.bits} {adlerBV : BitVec IntKind.u64.bits}
    {wrap : Int} {vals_s : FieldVals} {wS : List String} {rest : List AnnStmt}
    {retTy : CTy} {k : ContPost} {regs : RegEnv}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_ad : contracts "adler32" = some (adler32_vcTermSpec (ext := zlibExt userExt) h.base).toCallContract)
    (hctr_cr : contracts "crc32" = some (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).toCallContract)
    (hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (hok_d : StructLayoutOK prog.tags internalStateSchema)
    (sh2 : SymHeap1 prog.tags m os m2 os sb soff zStreamSchema vals_s wS (fun _ => False))
    (hr_strm : regs.lookup "strm" =
      some (.ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))))
    (hr_buf : regs.lookup "buf" =
      some (.ptr bb boff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))))
    (hr_len : regs.lookup "len" = some (.int .u32 r, .int .u32))
    (hr_ad : regs.lookup "adler32" = none)
    (hr_cr : regs.lookup "crc32" = none)
    (hv_st : vals_s "state" = some (.ptr stBid 0))
    (hv_ad : vals_s "adler" = some (.int .u64 adlerBV))
    (hst_some2 : ∃ stblk, m2.blocks stBid = some stblk)
    (hwrap_rf : readField? prog.tags m2 (.ptr stBid 0) "internal_state" "wrap" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits wrap)))
    (hread_buf2 : Readable m2 (.ptr bb boff) r.toNat)
    (hcont : ∀ m_ck adler' wS',
      (∀ f ∈ wS', f ∈ "adler" :: wS) →
      SymHeap1 prog.tags m os m_ck os sb soff zStreamSchema
        (vals_s.set "adler" (.int .u64 adler')) wS' (fun _ => False) →
      (∀ x, x < m2.nextBlock → x ≠ sb → m_ck.blocks x = m2.blocks x) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
        { regs := regs, stack := [], mem := m_ck, os := os } rest) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
      { regs := regs, stack := [], mem := m2, os := os }
      (.ifStmt (.binary .eq (.arrow (.arrow (.var "strm") "state") "wrap") (.lit 1 .i32 .none .dec none))
        (.block [.expr (.assign .eq (.arrow (.var "strm") "adler")
          (.call (.var "adler32") [.arrow (.var "strm") "adler", .var "buf", .var "len"]))])
        (some (.ifStmt (.binary .eq (.arrow (.arrow (.var "strm") "state") "wrap") (.lit 2 .i32 .none .dec none))
          (.block [.expr (.assign .eq (.arrow (.var "strm") "adler")
            (.call (.var "crc32") [.arrow (.var "strm") "adler", .var "buf", .var "len"]))])
          none)) :: rest) := by
  let fadler := adler32_vcTermSpec (ext := zlibExt userExt) h.base
  let fcrc := crc32ProtoCallSpec (ext := zlibExt userExt) h.base
  refine vcStmtListGen_if_join
    (fun s' => ∃ m_ck adler' wS',
      s' = { regs := regs, stack := [], mem := m_ck, os := os } ∧
      (∀ f ∈ wS', f ∈ "adler" :: wS) ∧
      SymHeap1 prog.tags m os m_ck os sb soff zStreamSchema
        (vals_s.set "adler" (.int .u64 adler')) wS' (fun _ => False) ∧
      (∀ x, x < m2.nextBlock → x ≠ sb → m_ck.blocks x = m2.blocks x))
    ?_ (fun s' ⟨m_ck, adler', wS', hs', hsub, sh', hblks'⟩ => hs' ▸ hcont m_ck adler' wS' hsub sh' hblks')
  have hvn_i32 : ∀ bv, valIntNum .i32 bv = bv.toInt := fun _ => rfl
  rw [vcExprR_binary_mk]
  refine vcExprR_strm_state_wrap hok_d sh2.sAt hr_strm hv_st hst_some2 hwrap_rf ?_
  unfold vcExprR vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  simp only [hvn_i32, BitVec.ofInt_toInt]
  refine ⟨trivial, ?_⟩
  by_cases hw1 : (BitVec.ofInt 32 wrap == 1#32) = true
  · have hcmp1 : Sem.cmpOrd .eq (BitVec.ofInt IntKind.i32.bits wrap).toInt
        (BitVec.ofInt IntKind.i32.bits 1).toInt = true := by
      have e : BitVec.ofInt 32 wrap = 1#32 := eq_of_beq hw1
      change Sem.cmpOrd .eq (BitVec.ofInt 32 wrap).toInt (1#32).toInt = true; rw [e]; rfl
    unfold vcBranch vcTruthy; simp only [hcmp1, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    apply sh1_vcExprDiscard_assign_arrow (sty := .typedef "z_stream" (.structTy "z_stream_s"))
      sh2.sAt hr_strm
    focus decide
    focus str_not_mem_tac
    focus rfl
    focus rfl
    focus deflate_schema_field_tac
    focus decide
    rw [vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base hr_ad
      rfl adler32_not_global adler32_not_enum (Zlib.Proof.prog_fnProtos_adler32 h.base) ?_
    dsimp only [CTy.unqual]; rw [hctr_ad]; dsimp only [CallSpec.toCallContract]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    unfold vcCallArgs
    apply sh1_vcExprR_arrow (sty := .typedef "z_stream" (.structTy "z_stream_s"))
      sh2.sAt hr_strm
    focus decide
    focus str_not_mem_tac
    focus rfl
    focus rfl
    focus deflate_schema_field_tac
    focus decide
    focus (intro _ hp; cases hp)
    focus exact hv_ad
    unfold vcCallArgs vcExprR; dsimp only; rw [hr_buf]; refine ⟨by decide, by str_not_mem_tac, Val.noConfusion, ?_⟩
    unfold vcCallArgs vcExprR; dsimp only; rw [hr_len]; refine ⟨by decide, by str_not_mem_tac, Val.noConfusion, ?_⟩
    unfold vcCallArgs
    dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
    have hco_ad : Sem.coerceCallArgs m2 fadler.paramTys fadler.variadic
        [(.int .u64 adlerBV, .int .u64),
         (.ptr bb boff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
         (.int .u32 r, .int .u32)] =
        some [.int .u64 adlerBV, .ptr bb boff, .int .u32 r] := by
      have hp_a : fadler.paramTys = [.typedef "uLong" (.int .u64),
          .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
          .typedef "uInt" (.int .u32)] := rfl
      have hv_a : fadler.variadic = false := rfl
      rw [hp_a, hv_a]
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        Sem.ofIntCast, IntKind.signed]
    rw [hco_ad]; dsimp only
    refine ⟨⟨adlerBV, .ptr bb boff, r, rfl, Or.inr ⟨bb, boff, rfl⟩,
      fun h1 => h1 ▸ hread_buf2, fun _ => Or.inr (Or.inr hread_buf2)⟩, ?_⟩
    rintro rv_ad m3 os3 ⟨rfl, hro3, bv_ad, rfl⟩
    have sh3 := sh1_step_roExt sh2 hro3
    apply sh1_vc_assign_eq (cv := .int .u64 bv_ad) sh3 "adler"
    focus deflate_schema_field_tac
    focus rfl
    focus rfl
    focus decide
    focus (intro _ hp; cases hp)
    focus exact vcPureCast_uLong_self bv_ad
    focus (simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
    intro m4 sh4 hmut4_ne
    simp only [SymState.exitBlock, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil, kJoinOf]
    exact ⟨m4, bv_ad, "adler" :: wS, rfl, fun _ hf => hf, sh4, fun x hlt hne =>
      (hmut4_ne x hne).trans (hro3.2.1 x hlt)⟩
  · have hcmp1 : Sem.cmpOrd .eq (BitVec.ofInt IntKind.i32.bits wrap).toInt
        (BitVec.ofInt IntKind.i32.bits 1).toInt = false :=
      beq_false_of_ne (fun heq => hw1 (beq_iff_eq.mpr (BitVec.eq_of_toInt_eq heq)))
    unfold vcBranch vcTruthy; simp only [hcmp1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    refine vcExprR_strm_state_wrap hok_d sh2.sAt hr_strm hv_st hst_some2 hwrap_rf ?_
    unfold vcExprR vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
    rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
    simp only [hvn_i32, BitVec.ofInt_toInt]
    refine ⟨trivial, ?_⟩
    by_cases hw2 : (BitVec.ofInt 32 wrap == 2#32) = true
    · have hcmp2 : Sem.cmpOrd .eq (BitVec.ofInt IntKind.i32.bits wrap).toInt
          (BitVec.ofInt IntKind.i32.bits 2).toInt = true := by
        have e : BitVec.ofInt 32 wrap = 2#32 := eq_of_beq hw2
        change Sem.cmpOrd .eq (BitVec.ofInt 32 wrap).toInt (2#32).toInt = true; rw [e]; rfl
      unfold vcBranch vcTruthy; simp only [hcmp2, ↓reduceIte]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
      apply sh1_vcExprDiscard_assign_arrow (sty := .typedef "z_stream" (.structTy "z_stream_s"))
        sh2.sAt hr_strm
      focus decide
      focus str_not_mem_tac
      focus rfl
      focus rfl
      focus deflate_schema_field_tac
      focus decide
      rw [vcExprR_call_mk]
      refine vcExprR_var_fnProto h.base hr_cr
        rfl crc32_not_global crc32_not_enum (Zlib.Proof.prog_fnProtos_crc32 h.base) ?_
      dsimp only [CTy.unqual]; rw [hctr_cr]; dsimp only [CallSpec.toCallContract]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      unfold vcCallArgs
      apply sh1_vcExprR_arrow (sty := .typedef "z_stream" (.structTy "z_stream_s"))
        sh2.sAt hr_strm
      focus decide
      focus str_not_mem_tac
      focus rfl
      focus rfl
      focus deflate_schema_field_tac
      focus decide
      focus (intro _ hp; cases hp)
      focus exact hv_ad
      unfold vcCallArgs vcExprR; dsimp only; rw [hr_buf]; refine ⟨by decide, by str_not_mem_tac, Val.noConfusion, ?_⟩
      unfold vcCallArgs vcExprR; dsimp only; rw [hr_len]; refine ⟨by decide, by str_not_mem_tac, Val.noConfusion, ?_⟩
      unfold vcCallArgs
      dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
      have hco_cr : Sem.coerceCallArgs m2 fcrc.paramTys fcrc.variadic
          [(.int .u64 adlerBV, .int .u64),
           (.ptr bb boff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
           (.int .u32 r, .int .u32)] =
          some [.int .u64 adlerBV, .ptr bb boff, .int .u32 r] := by
        have hp_c : fcrc.paramTys = [.typedef "uLong" (.int .u64),
            .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
            .typedef "uInt" (.int .u32)] := rfl
        have hv_c : fcrc.variadic = false := rfl
        rw [hp_c, hv_c]
        simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
          Sem.ofIntCast, IntKind.signed]
      rw [hco_cr]; dsimp only
      refine ⟨crc32Pre_of_baseInv h.base hlib2.2.2 (Or.inr ⟨bb, boff, rfl⟩) (Or.inr (Or.inr hread_buf2)), ?_⟩
      rintro rv_cr m3 os3 ⟨rfl, hro3, bv_cr, rfl⟩
      have sh3 := sh1_step_roExt sh2 hro3
      apply sh1_vc_assign_eq (cv := .int .u64 bv_cr) sh3 "adler"
      focus deflate_schema_field_tac
      focus rfl
      focus rfl
      focus decide
      focus (intro _ hp; cases hp)
      focus exact vcPureCast_uLong_self bv_cr
      focus (simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
      intro m4 sh4 hmut4_ne
      simp only [SymState.exitBlock, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil, kJoinOf]
      exact ⟨m4, bv_cr, "adler" :: wS, rfl, fun _ hf => hf, sh4, fun x hlt hne =>
        (hmut4_ne x hne).trans (hro3.2.1 x hlt)⟩
    · have hcmp2 : Sem.cmpOrd .eq (BitVec.ofInt IntKind.i32.bits wrap).toInt
          (BitVec.ofInt IntKind.i32.bits 2).toInt = false :=
        beq_false_of_ne (fun heq => hw2 (beq_iff_eq.mpr (BitVec.eq_of_toInt_eq heq)))
      unfold vcBranch vcTruthy; simp only [hcmp2, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      dsimp only [kJoinOf]
      have sh_id : SymHeap1 prog.tags m os m2 os sb soff zStreamSchema
          (vals_s.set "adler" (.int .u64 adlerBV)) wS (fun _ => False) :=
        sh2.congr_vals (fun f v _ hfv => by
          by_cases he : f.name = "adler"
          · rw [he, FieldVals.set_self] at hfv; rw [he]; exact hfv.symm ▸ hv_ad
          · rwa [fieldVals_set_ne_dw _ _ he] at hfv)
      exact ⟨m2, adlerBV, wS, rfl, fun _ hf => .tail _ hf, sh_id, fun _ _ _ => rfl⟩

/-- Step statements 6..9 of `read_buf` (checksum branch + `next_in += len` + `total_in += len` + `return len`). -/
theorem readBuf_tail_vc {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {sb ib bb : BlockId} {soff ioff boff : Int64}
    {iblk bblk bblk1 bblk2 : Block} {size r : BitVec IntKind.u32.bits} {dw : DeflateWitness}
    {availIn lenN ti adler : Nat} {wrap : Int} {vals1 : FieldVals} {bytes : List MemByte}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_ad : contracts "adler32" = some (adler32_vcTermSpec (ext := zlibExt userExt) h.base).toCallContract)
    (hctr_cr : contracts "crc32" = some (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).toCallContract)
    (hok_d : StructLayoutOK prog.tags internalStateSchema)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hwin : DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw)
    (hsb_not : sb ∉ dw.ownedList)
    (r_ni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr ib ioff))
    (r_ai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn)
    (hai_lt32 : availIn < 2 ^ IntKind.u32.bits)
    (hib0 : m.blocks ib = some iblk)
    (hin_i0 : Mem.inBounds iblk ioff availIn = true)
    (hbytes_i0 : ∀ j < availIn, ∃ u : UInt8, iblk.bytes (ioff.toInt.toNat + j) = .byte u)
    (hbb0 : m.blocks bb = some bblk)
    (hbperm0 : bblk.perm = .rw)
    (hin_b0 : Mem.inBounds bblk boff lenN = true)
    (hbb_not : ¬ (bb = sb ∨ bb = dw.stBid ∨ bb = dw.prevBid ∨ bb = dw.headBid ∨ bb = dw.pbufBid))
    (hsep_ib_bb : SeparatedSlices (.ptr ib ioff) availIn (.ptr bb boff) lenN) (hib_ne_sb : ib ≠ sb)
    (hlen_eq : lenN = min availIn size.toNat) (hlen_pos : 0 < lenN) (hr_nat : r.toNat = lenN)
    (hm1_unt : ∀ x, (m.blocks x).isSome = true → x ≠ sb → m1.blocks x = m.blocks x)
    (hm1_ib : m1.blocks ib = m.blocks ib) (hm1_bb : m1.blocks bb = m.blocks bb)
    (hbb1 : m1.blocks bb = some bblk1) (hbb2 : m2.blocks bb = some bblk2)
    (hother2 : ∀ x, x ≠ bb → m2.blocks x = m1.blocks x)
    (hwa2 : BlockWrittenAt bblk1 bblk2 boff bytes)
    (hread_buf2 : Readable m2 (.ptr bb boff) lenN)
    (hpreserve_bytes2 : ∀ hw, (∀ j < hw, ∃ u : UInt8, bblk1.bytes j = .byte u) →
      ∀ j < hw, ∃ u : UInt8, bblk2.bytes j = .byte u)
    (heff_02 : LocalEffect m m2 os os
      [(sb, soff.toInt.toNat, soff.toInt.toNat + 112),
       (bb, boff.toInt.toNat, boff.toInt.toNat + lenN)]
      (fun _ => False) (fun _ => False) (fun _ => False))
    (sh1 : SymHeap1 prog.tags m os m1 os sb soff zStreamSchema vals1 ["avail_in"] (fun _ => False))
    (hv1_ai : vals1 "avail_in" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits (availIn - lenN))))
    (hv1_ni : vals1 "next_in" = some (.ptr ib ioff))
    (hv1_ti : vals1 "total_in" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits ti)))
    (hv1_ad : vals1 "adler" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits adler)))
    (hv1_st : vals1 "state" = some (.ptr dw.stBid 0))
    (hwrap_rf2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "wrap" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits wrap)))
    {k : ContPost}
    (hk_ret : ∀ m_end,
      FrozenReadBufPost' prog gEnv m0 os0 m os [.ptr sb soff, .ptr bb boff, .int .u32 size] (.int .u32 r) m_end os →
      k.onReturn (.int .u32 r) m_end os) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv
      (.int .u32) k
      { regs := [("len", .int .u32 r, .int .u32),
                 ("size", .int .u32 size, .int .u32),
                 ("buf", .ptr bb boff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
                 ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := m2, os := os }
      [.ifStmt (.binary .eq (.arrow (.arrow (.var "strm") "state") "wrap") (.lit 1 .i32 .none .dec none))
         (.block [.expr (.assign .eq (.arrow (.var "strm") "adler")
           (.call (.var "adler32") [.arrow (.var "strm") "adler", .var "buf", .var "len"]))])
         (some (.ifStmt (.binary .eq (.arrow (.arrow (.var "strm") "state") "wrap") (.lit 2 .i32 .none .dec none))
           (.block [.expr (.assign .eq (.arrow (.var "strm") "adler")
             (.call (.var "crc32") [.arrow (.var "strm") "adler", .var "buf", .var "len"]))])
           none)),
       .expr (.assign .addEq (.arrow (.var "strm") "next_in") (.var "len")),
       .expr (.assign .addEq (.arrow (.var "strm") "total_in") (.var "len")),
       .returnStmt (some (.var "len"))] := by
  have hm2_sb : m2.blocks sb = m1.blocks sb := hother2 sb (fun e => hbb_not (Or.inl e.symm))
  have sh2_sb : SymHeap1 prog.tags m2 os m2 os sb soff zStreamSchema vals1 [] (fun _ => False) :=
    SymHeap1.init (sh1.sAt.of_blocks_eq hm2_sb)
  have hlen_le_ai : lenN ≤ availIn := hlen_eq ▸ Nat.min_le_left _ _
  have hst_some2 : ∃ stblk, m2.blocks dw.stBid = some stblk := by
    obtain ⟨stblk, hstb, _⟩ := hwin.1.2.1
    exact ⟨stblk, ((hother2 dw.stBid (fun e => hbb_not (Or.inr (Or.inl e.symm)))).trans
      (hm1_unt dw.stBid (by simp [hstb]) (fun e => hsb_not (e ▸ by simp [DeflateWitness.ownedList])))).trans hstb⟩
  refine readBuf_checksum_branch h userExt hctr_ad hctr_cr hlib2 hok_d sh2_sb
    (by reg_lookup_tac) (by reg_lookup_tac) (by reg_lookup_tac) (by reg_lookup_tac) (by reg_lookup_tac)
    hv1_st hv1_ad hst_some2 hwrap_rf2 (by rw [hr_nat]; exact hread_buf2) ?_
  intro m_ck adler' wS_ck hwS_ck sh_ck hck_blks
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  sh1_write_lhs sh_ck
  unfold vcExprR
  simp only [RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  apply sh1_vc_assign_compound sh_ck "next_in" rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv1_ni)
  focus (intro _ hp; cases hp)
  obtain ⟨iblk2, hm2_ib, hisz2⟩ : ∃ iblk2, m2.blocks ib = some iblk2 ∧ iblk2.size = iblk.size := by
    by_cases hbe : ib = bb
    · subst hbe
      rw [hm1_bb, hib0] at hbb1; cases hbb1
      exact ⟨bblk2, hbb2, hwa2.1.1⟩
    · exact ⟨iblk, (hother2 ib hbe).trans (hm1_ib.trans hib0), rfl⟩
  have hmck_ib : m_ck.blocks ib = some iblk2 :=
    (hck_blks ib (lt_nextBlock_of_some hm2_ib) hib_ne_sb).trans hm2_ib
  have hadd_ni : Sem.evalPtrAdd zlibPointerConfig prog.tags m_ck (.ptr ib ioff)
      (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) (r.toNat : Int) =
      some (.ptr ib (Int64.ofInt (ioff.toInt + lenN))) := by
    obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin_i0
    have hszlt := iblk2.sizeLt; rw [ptrDiffLimit_val] at hszlt
    have hsz' : ioff.toInt.toNat + availIn ≤ iblk2.size := hisz2.symm ▸ hsz
    have helem : (max 1 (sizeofTy prog.tags (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) : Int) = 1 := by
      rw [← sizeofTy_unqual]; change (max 1 (sizeofTy prog.tags (.int .u8)) : Int) = 1; rw [sizeofTy_int]; rfl
    unfold Sem.evalPtrAdd
    rw [hr_nat]
    have hnz : ((lenN : Int) == 0) = false := beq_false_of_ne (by omega)
    have hlo : (0 : Int) ≤ ioff.toInt + ↑lenN := by omega
    have hhi : ioff.toInt + ↑lenN ≤ ↑iblk2.size := by omega
    simp only [hnz, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hmck_ib, helem,
      Int.mul_one, bind, Option.bind, pure, Pure.pure, guard, hlo, hhi, decide_true, Bool.and_self,
      ↓reduceIte]
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
    hadd_ni, Option.map]
  refine vcCast_of_pure (rv := .ptr ib (Int64.ofInt (ioff.toInt + lenN))) rfl ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨ib, _, rfl⟩, fun m5 sh5 => ?_⟩
  clear sh_ck
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  sh1_write_lhs sh5
  unfold vcExprR
  simp only [RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  apply sh1_vc_assign_compound sh5 "total_in" rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv1_ti)
  focus (intro _ hp; cases hp)
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u64.usualArith .u32 = .u64 from rfl]
  simp only [IntKind.signed, Bool.false_eq_true]
  refine ⟨fun h => h.elim, ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, fun m_end sh_end => ?_⟩
  clear sh5
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  unfold vcExprR
  simp only [RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isVoid]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcCast_of_pure (vcPureCast_u32_self r) ?_
  dsimp only [SymState.exitFn, freeStack_nil]
  apply hk_ret m_end
  have heff_all : LocalEffect m m_end os os
      [(sb, soff.toInt.toNat, soff.toInt.toNat + 112),
       (bb, boff.toInt.toNat, boff.toInt.toNat + lenN)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc heff_02 sh_end.eff (fun _ _ hin => hin)
      (fun _ _ ⟨rg, hrg, hrb, hlo, hhi⟩ => by
        simp only [List.mem_singleton] at hrg; subst hrg
        exact ⟨(sb, soff.toInt.toNat, soff.toInt.toNat + 112), .head _, hrb, hlo, hhi⟩)
      (fun _ ht => ht)
      (fun _ ⟨rg, hrg, hrb⟩ => by
        simp only [List.mem_singleton] at hrg; subst hrg
        exact ⟨(sb, soff.toInt.toNat, soff.toInt.toNat + 112), .head _, hrb⟩)
      (fun _ h => h) (fun _ h => h)
  have hm_end_bb : m_end.blocks bb = m2.blocks bb := by
    refine sh_end.eff.2.2.1 bb (by simp [hbb2]) ?_ id id
    rintro ⟨rg, hrg, hrx⟩; simp only [List.mem_singleton] at hrg; subst hrg
    exact hbb_not (Or.inl hrx.symm)
  have hwin_bytes_end : ∀ wblk, m.blocks dw.winBid = some wblk →
      ∃ wblk', m_end.blocks dw.winBid = some wblk' ∧ BlockMetaEq wblk wblk' ∧
        ∀ hw, (∀ j < hw, ∃ u : UInt8, wblk.bytes j = .byte u) →
          ∀ j < hw, ∃ u : UInt8, wblk'.bytes j = .byte u := by
    intro wblk hwb0
    have hm_end_win : m_end.blocks dw.winBid = m2.blocks dw.winBid := by
      have hsome2 : (m2.blocks dw.winBid).isSome = true := by
        by_cases he : dw.winBid = bb
        · subst he; simp [hbb2]
        · rw [hother2 dw.winBid he, hm1_unt dw.winBid (by simp [hwb0])
            (fun es => hsb_not (es ▸ by simp [DeflateWitness.ownedList]))]; simp [hwb0]
      refine sh_end.eff.2.2.1 dw.winBid hsome2 ?_ id id
      rintro ⟨rg, hrg, hrx⟩; simp only [List.mem_singleton] at hrg; subst hrg
      dsimp only at hrx; rw [hrx] at hsb_not; exact hsb_not (by simp [DeflateWitness.ownedList])
    by_cases he : dw.winBid = bb
    · subst he; rw [hm1_bb, hwb0] at hbb1; cases hbb1
      exact ⟨bblk2, hm_end_win.trans hbb2, hwa2.1, hpreserve_bytes2⟩
    · exact ⟨wblk, hm_end_win.trans ((hother2 dw.winBid he).trans
        ((hm1_unt dw.winBid (by simp [hwb0])
          (fun es => hsb_not (es ▸ by simp [DeflateWitness.ownedList]))).trans hwb0)),
        BlockMetaEq.refl wblk, fun _ hi => hi⟩
  refine readBuf_pos_post h hlib htc hwin hsb_not r_ni r_ai
    ⟨ib, ioff, iblk, rfl, hib0, hin_i0, hbytes_i0⟩
    ⟨bb, boff, bblk, rfl, hbb0, hbperm0, hin_b0⟩
    hbb_not hib_ne_sb hsep_ib_bb
    hlen_eq hlen_pos hr_nat heff_all sh_end.sAt
    (wS := "total_in" :: "next_in" :: wS_ck ++ ["avail_in"])
    (fun f hf hnw => ?_)
    (fun k hk => ?_)
    (sh_end.sAt.readField?_eq (fld := "next_in") rfl (by deflate_schema_field_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _))
    (sh_end.sAt.readNatField?_u32 (fld := "avail_in") rfl (by deflate_schema_field_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac),
              fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv1_ai)
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show availIn - lenN < 2 ^ 32 by
        have hai : availIn < 2 ^ 32 := hai_lt32; omega))))
    (sh_end.sAt.readNatField?_u64 (fld := "total_in") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _) rfl)
    (sh_end.sAt.readNatField?_u64 (fld := "adler") rfl (by deflate_schema_field_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
      rfl)
    (by rcases hread_buf2 with ⟨_, _, bblk', hp, hb', hin', hby'⟩; cases hp
        exact ⟨bb, boff, bblk', rfl, hm_end_bb.trans hb', hin', hby'⟩)
    hwin_bytes_end
  · rw [List.mem_append] at hnw
    have h1 := sh_end.unchanged f hf (fun hm => hnw (Or.inl hm))
    rw [readVal_eq_of_blocks_eq prog.tags hm2_sb] at h1
    exact h1.trans (sh1.unchanged f hf (fun hm => hnw (Or.inr hm)))
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    rcases hk with (rfl | rfl | hck) | rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have hk1 := hwS_ck k hck; simp only [List.mem_singleton] at hk1; subst hk1
      exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

/-- Step statements 4..9 of `read_buf` when `lenN = min availIn size.toNat > 0`. -/
theorem readBuf_pos_vc {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {sb ib bb : BlockId} {soff ioff boff : Int64}
    {iblk bblk : Block} {size r : BitVec IntKind.u32.bits} {dw : DeflateWitness}
    {availIn lenN ti adler : Nat} {wrap : Int} {vals0 : FieldVals}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_mc : contracts "memcpy" = some (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).toCallContract)
    (hctr_ad : contracts "adler32" = some (adler32_vcTermSpec (ext := zlibExt userExt) h.base).toCallContract)
    (hctr_cr : contracts "crc32" = some (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).toCallContract)
    (hok_d : StructLayoutOK prog.tags internalStateSchema)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hwin : DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw)
    (hsb_not : sb ∉ dw.ownedList)
    (r_ni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr ib ioff))
    (r_ai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn)
    (hai_lt32 : availIn < 2 ^ IntKind.u32.bits)
    (hib0 : m.blocks ib = some iblk)
    (hin_i0 : Mem.inBounds iblk ioff availIn = true)
    (hbytes_i0 : ∀ j < availIn, ∃ u : UInt8, iblk.bytes (ioff.toInt.toNat + j) = .byte u)
    (hbb0 : m.blocks bb = some bblk)
    (hbperm0 : bblk.perm = .rw)
    (hin_b0 : Mem.inBounds bblk boff lenN = true)
    (hbb_not : ¬ (bb = sb ∨ bb = dw.stBid ∨ bb = dw.prevBid ∨ bb = dw.headBid ∨ bb = dw.pbufBid))
    (hsep_ib_bb : SeparatedSlices (.ptr ib ioff) availIn (.ptr bb boff) lenN) (hib_ne_sb : ib ≠ sb)
    (hlen_eq : lenN = min availIn size.toNat) (hlen_pos : 0 < lenN) (hr_nat : r.toNat = lenN)
    (hwrap_rf : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "wrap" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits wrap)))
    (sh : SymHeap1 prog.tags m os m os sb soff zStreamSchema vals0 [] (fun _ => False))
    (hv_ai : vals0 "avail_in" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits availIn)))
    (hv_ni : vals0 "next_in" = some (.ptr ib ioff))
    (hv_ti : vals0 "total_in" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits ti)))
    (hv_ad : vals0 "adler" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits adler)))
    (hv_st : vals0 "state" = some (.ptr dw.stBid 0))
    {k : ContPost}
    (hk_ret : ∀ m_end,
      FrozenReadBufPost' prog gEnv m0 os0 m os [.ptr sb soff, .ptr bb boff, .int .u32 size] (.int .u32 r) m_end os →
      k.onReturn (.int .u32 r) m_end os) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv
      (.int .u32) k
      { regs := [("len", .int .u32 r, .int .u32),
                 ("size", .int .u32 size, .int .u32),
                 ("buf", .ptr bb boff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
                 ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := m, os := os }
      [.expr (.assign .subEq (.arrow (.var "strm") "avail_in") (.var "len")),
       .expr (.call (.var "memcpy") [.var "buf", .arrow (.var "strm") "next_in", .var "len"]),
       .ifStmt (.binary .eq (.arrow (.arrow (.var "strm") "state") "wrap") (.lit 1 .i32 .none .dec none))
         (.block [.expr (.assign .eq (.arrow (.var "strm") "adler")
           (.call (.var "adler32") [.arrow (.var "strm") "adler", .var "buf", .var "len"]))])
         (some (.ifStmt (.binary .eq (.arrow (.arrow (.var "strm") "state") "wrap") (.lit 2 .i32 .none .dec none))
           (.block [.expr (.assign .eq (.arrow (.var "strm") "adler")
             (.call (.var "crc32") [.arrow (.var "strm") "adler", .var "buf", .var "len"]))])
           none)),
       .expr (.assign .addEq (.arrow (.var "strm") "next_in") (.var "len")),
       .expr (.assign .addEq (.arrow (.var "strm") "total_in") (.var "len")),
       .returnStmt (some (.var "len"))] := by
  let fmemcpy := memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)
  have hlen_le_ai : lenN ≤ availIn := hlen_eq ▸ Nat.min_le_left _ _
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  sh1_write_lhs sh
  unfold vcExprR
  simp only [RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  apply sh1_vc_assign_compound sh "avail_in" rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus exact hv_ai
  focus (intro _ hp; cases hp)
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have hvn_u32 : ∀ bv, valIntNum .u32 bv = (bv.toNat : Int) := fun _ => rfl
  have hr_id32 : BitVec.ofInt IntKind.u32.bits (r.toNat : Int) = r := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq r
  have hai_id32 : BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u32.bits availIn).toNat : Int) =
      BitVec.ofNat IntKind.u32.bits availIn := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [hvn_u32, hai_id32, hr_id32]
  refine ⟨fun h => False.elim (Bool.noConfusion h), ?_⟩
  have hsub_ai : BitVec.ofNat IntKind.u32.bits availIn - r =
      BitVec.ofNat IntKind.u32.bits (availIn - lenN) := by
    apply BitVec.eq_of_toNat_eq
    have hw : (2:Nat) ^ IntKind.u32.bits = 4294967296 := rfl
    have hai := hai_lt32; rw [hw] at hai
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hr_nat, hw]
    omega
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat IntKind.u32.bits (availIn - lenN)))
    (by dsimp only [vcPureCast?, FieldDesc.ty, CTy.unqual, CTy.isVoid, CTy.intKind?]; rw [hsub_ai]
        simp only [Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast, IntKind.signed, valIntNum,
          BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]) ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, fun m1 sh1 => ?_⟩
  clear sh
  have hm1_unt : ∀ x, (m.blocks x).isSome = true → x ≠ sb → m1.blocks x = m.blocks x := by
    intro x hsx hne
    refine sh1.eff.2.2.1 x hsx ?_ id id
    rintro ⟨rg, hrg, hrx⟩; simp only [List.mem_singleton] at hrg; subst hrg; exact hne hrx.symm
  have hm1_ib : m1.blocks ib = m.blocks ib := hm1_unt ib (by simp [hib0]) hib_ne_sb
  have hm1_bb : m1.blocks bb = m.blocks bb := hm1_unt bb (by simp [hbb0]) (fun e => hbb_not (Or.inl e))
  let n64 : BitVec 64 := BitVec.ofNat 64 lenN
  have hsz32 : size.toNat < 2 ^ 32 := size.isLt
  have hlen_lt64 : lenN < 2 ^ 64 := by omega
  have hn64_nat : n64.toNat = lenN := by
    show (BitVec.ofNat 64 lenN).toNat = lenN
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlen_lt64
  obtain ⟨bytes, bblk1, hbb1, _, hin_b1, hrd_mc, hlen_bytes, hconcr_bytes, hmc_pre⟩ :=
    memcpy_pre_of_readable_writable_sep (os := os)
      ⟨ib, ioff, iblk, rfl, hm1_ib.trans hib0, hin_i0, hbytes_i0⟩
      hlen_le_ai ⟨bb, boff, bblk, rfl, hm1_bb.trans hbb0, hbperm0, hin_b0⟩ hsep_ib_bb hn64_nat
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard; rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl memcpy_not_global memcpy_not_enum h.prog_fnProtos_memcpy ?_
  dsimp only [CTy.unqual]; rw [hctr_mc]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs vcExprR
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  apply sh1_vcExprR_arrow sh1.sAt
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _ hp; cases hp)
  focus (rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_ni)
  unfold vcCallArgs vcExprR
  simp only [RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hco_mc : Sem.coerceCallArgs m1 fmemcpy.paramTys fmemcpy.variadic
      [(.ptr bb boff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.ptr ib ioff, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
       (.int .u32 r, .int .u32)] =
      some [.ptr bb boff, .ptr ib ioff, .int .u64 n64] := by
    have hp_m : fmemcpy.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
    have hv_m : fmemcpy.variadic = false := rfl
    rw [hp_m, hv_m]
    have h64_r : BitVec.setWidth IntKind.u64.bits r = n64 := by
      apply BitVec.eq_of_toNat_eq
      show (BitVec.setWidth 64 r).toNat = n64.toNat
      rw [BitVec.toNat_setWidth, hr_nat, hn64_nat]; exact Nat.mod_eq_of_lt hlen_lt64
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
      Sem.ofIntCast, IntKind.signed, h64_r]
  rw [hco_mc]; dsimp only; refine ⟨hmc_pre, ?_⟩
  rintro rv_mc m2 os2 ⟨bd', bs', od', os_', n', hargs_mc, _, hos2, hnext2, hother2, hwr2⟩
  subst os2
  injection hargs_mc with e0 t1; injection e0 with e_bd e_od
  injection t1 with e1 t2; injection e1 with e_bs e_os
  injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
  subst bd' od' bs' os_' n'
  obtain ⟨bblk2, hbb2, hwa2⟩ := hwr2 bblk1 bytes hbb1 hrd_mc
  obtain ⟨hmut_bb, hread_buf2, hpreserve_bytes2⟩ := memcpy_post_facts hlen_bytes hconcr_bytes hbb1 hin_b1 hnext2 hother2 hbb2 hwa2
  have heff_bb : LocalEffect m1 m2 os os [(bb, boff.toInt.toNat, boff.toInt.toNat + lenN)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.of_memMutRange hmut_bb (by simp [hbb1])
  have heff_02 : LocalEffect m m2 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112), (bb, boff.toInt.toNat, boff.toInt.toNat + lenN)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc sh1.eff heff_bb
      (fun _ _ ⟨rg, hrg, hrb, hlo, hhi⟩ => by simp only [List.mem_singleton] at hrg; subst hrg; exact ⟨_, .head _, hrb, hlo, hhi⟩)
      (fun _ _ ⟨rg, hrg, hrb, hlo, hhi⟩ => by simp only [List.mem_singleton] at hrg; subst hrg; exact ⟨_, .tail _ (.head _), hrb, hlo, hhi⟩)
      (fun _ ⟨rg, hrg, hrb⟩ => by simp only [List.mem_singleton] at hrg; subst hrg; exact ⟨_, .head _, hrb⟩)
      (fun _ ⟨rg, hrg, hrb⟩ => by simp only [List.mem_singleton] at hrg; subst hrg; exact ⟨_, .tail _ (.head _), hrb⟩) (fun _ h => h) (fun _ h => h)
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := by
    refine LocalEffect.to_libGlobalsOk hlib heff_02 (fun x hm0x hne => ⟨?_, id, id⟩)
    rintro ⟨rg, hrg, hrx⟩; obtain ⟨blk0, hblk0⟩ := Option.isSome_iff_exists.mp hm0x
    have hro0 := hlib.2.1.1 x blk0 hblk0 hne; have hm_x := (hlib.2.2.roGlobals x hm0x hne).trans hblk0
    rcases htc with ⟨_, _, sblk0, hps, hsblk0, hsperm0, _⟩; cases hps
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl <;> dsimp only at hrx <;> subst hrx
    · rw [hm_x] at hsblk0; cases hsblk0; rw [hsperm0] at hro0; cases hro0.1
    · rw [hm_x] at hbb0; cases hbb0; rw [hbperm0] at hro0; cases hro0.1
  have hm2_st : m2.blocks dw.stBid = m.blocks dw.stBid := by
    obtain ⟨stblk, hstb, _⟩ := hwin.1.2.1
    exact (hother2 dw.stBid (fun e => hbb_not (Or.inr (Or.inl e.symm)))).trans
      (hm1_unt dw.stBid (by simp [hstb]) (fun e => hsb_not (e ▸ by simp [DeflateWitness.ownedList])))
  exact readBuf_tail_vc h userExt hctr_ad hctr_cr hok_d hlib hlib2 htc hwin hsb_not r_ni r_ai hai_lt32
    hib0 hin_i0 hbytes_i0 hbb0 hbperm0 hin_b0 hbb_not hsep_ib_bb hib_ne_sb hlen_eq hlen_pos hr_nat hm1_unt hm1_ib hm1_bb
    hbb1 hbb2 hother2 hwa2 hread_buf2 hpreserve_bytes2 heff_02 sh1 (FieldVals.set_self _ _ _)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_ni) (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_ti)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_ad) (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_st)
    ((readField?_congr_block prog.tags hm2_st).trans hwrap_rf) hk_ret

end Zlib.Proof
