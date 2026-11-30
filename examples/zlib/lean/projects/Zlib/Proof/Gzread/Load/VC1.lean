import Zlib.Proof.Gzread.Load.Spec

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcExprR_gz_load_max {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u32 (BitVec.ofNat 32 (2 ^ 30))) (.int .u32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.binary .add (.paren (.binary .shr (.cast (.int .u32) (.unary .neg (.lit 1))) (.lit 2))) (.lit 1)) K := by
  unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR
  unfold vcExprR; unfold vcExprR
  dsimp only [vcUnary, vcCast, vcPureCast?, vcBinary, Sem.ofIntCast, vcIntUnOp, vcIntBinOp, valIntNum,
    CTy.intKind?, CTy.unqual, CTy.isVoid]
  simp (config := { decide := true }) only [IntKind.promote, IntKind.signed, IntKind.usualArith, IntKind.rank,
    IntKind.bits, CTy.unqual, BitVec.toInt_ofInt, ↓reduceIte, true_and]
  exact hk
end Zlib.Proof

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

/-- Initial register file of `gz_load` (parameters, last first). -/
abbrev gzLoadRegs0 (gz : BlockId) (bufPtr : Val) (len : BitVec 32) (hb : BlockId) (hoff : Int64) : RegEnv :=
  [("have", .ptr hb hoff, .ptr (.int .u32)), ("len", .int .u32 len, .int .u32),
   ("buf", bufPtr, .ptr (.int .u8)), ("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy))]


theorem TypedCell.of_writeVal {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    {p : Val} {t : CTy} (h : Sem.writeVal m b off ty v = some m') (hc : TypedCell tags m p t) :
    TypedCell tags m' p t := by
  obtain ⟨b', off', blk, hp, hb, hrw, hin, hal⟩ := hc
  by_cases hbb : b' = b
  · subst hbb; obtain ⟨_, _, hb'⟩ := writeVal_blocks_eq hb h; exact ⟨b', off', _, hp, hb', hrw, hin, hal⟩
  · exact ⟨b', off', blk, hp, (writeVal_blocks_ne h hbb).trans hb, hrw, hin, hal⟩

/-- `*x = rhs` for a register pointer `x`. -/
theorem vcExprDiscard_assign_deref_reg {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x : String}
    {rhs : CExpr} {b : BlockId} {off : Int64} {el : CTy}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hx : s.regs.lookup x = some (.ptr b off, .ptr el)) (hnmv : x ∉ mv) (hagg : isAggTy el = false)
    (hk : vcExprR prog cfg contracts baseEnv s mv mh rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg .eq s2 mv2 mh2 b off el rval rty fun _ _ s3 mv3 mh3 => K s3 mv3 mh3) :
    vcExprDiscard prog cfg contracts baseEnv s mv mh (.assign .eq (.deref (.var x)) rhs) K := by
  unfold vcExprDiscard; unfold vcExprL; unfold vcExprR; rw [hx]
  refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  simp only [CTy.decay, CTy.unqual, hagg, Bool.false_eq_true, ↓reduceIte]
  exact hk

/-- Store of `(unsigned)` of an `int` value into a typed `unsigned` cell. -/
theorem vcAssignPlaceFinish_u32_of_i32 {prog : Prog} {cfg : PointerConfig}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {off : Int64} {v : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : TypedCell prog.tags s.mem (.ptr b off) (.int .u32)) (hmh : ∀ p ∈ mh, p.1 ≠ b)
    (hk : ∀ m', Sem.writeVal s.mem b off (.int .u32) (.int .u32 v) = some m' →
      K (.int .u32 v) (.int .u32) { s with mem := m' } mv
        ((b, off, sizeofTy prog.tags (.int .u32)) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b off (.int .u32) (.int .i32 v) (.int .i32) K := by
  obtain ⟨b', off', blk, hp, hb, hrw, hin, hal⟩ := hc
  cases hp
  have hin' : Mem.inBounds blk off IntKind.u32.bytes = true := by
    have : sizeofTy prog.tags (.int .u32) = IntKind.u32.bytes := by rw [sizeofTy_int]
    rw [← this]; exact hin
  have hal' : Mem.isAligned blk off IntKind.u32.align = true := by
    have : alignofTy prog.tags (.int .u32) = IntKind.u32.align := by rw [alignofTy_int]
    rw [← this]; exact hal
  obtain ⟨m', hm'⟩ := writeVal_int_some (ty := .int .u32) (v := .int .u32 v)
    rfl rfl hb hrw hal' hin' rfl
  unfold vcAssignPlaceFinish
  refine ⟨⟨blk, hb⟩, fun p hp => Or.inl (hmh p hp), ?_⟩
  simp only [Sem.assignOpToBin?]
  refine vcCast_i32_to_u32 ⟨⟨_, rfl⟩, ?_⟩
  rw [hm']
  exact hk m' hm'

/-- Annotation config for `gz_load`: loop 0 (the `do`-`while`) carries `inv` / `meas`. -/
def gzLoadCfg (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnConfig :=
  { loops := fun i => if i = 0 then some ⟨inv, meas⟩ else none }

/-- The statements of the annotated `gz_load` body block. -/
def gzLoadBodyList (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  match annotateCStmt (gzLoadCfg inv meas) gzreadTU_fn_gz_load.body with
  | .block l => l
  | _ => []

/-- The body block's continuation (registers of the function entry restored on exit). -/
def gzLoadKBlk (k : ContPost) (n : Nat) : ContPost :=
  { normal := fun s' => k.normal (s'.exitBlock n 0)
    onBreak := fun s' => k.onBreak (s'.exitBlock n 0)
    onContinue := fun s' => k.onContinue (s'.exitBlock n 0)
    onReturn := k.onReturn
    onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock n 0) }

/-- Register file after the declarations. -/
abbrev gzLoadRegs1 (gz : BlockId) (bufPtr : Val) (len : BitVec 32) (hb : BlockId) (hoff : Int64) : RegEnv :=
  ("max", .int .u32 (BitVec.ofNat 32 (2 ^ 30)), .int .u32) :: ("get", .undef, .int .u32) ::
    ("ret", .undef, .int .i32) :: gzLoadRegs0 gz bufPtr len hb hoff

/-- Segment 1: declarations and `state->again = 0; errno = 0; *have = 0;`. -/
theorem gzLoad_prologue {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} {k : ContPost}
    {m : Mem} {os : OSState} {gz : BlockId} {bufPtr : Val} {len : BitVec 32} {hb : BlockId} {hoff : Int64}
    {eblk : Block}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty)
    (heb : m.blocks os0.errnoBlk = some eblk) (hes : eblk.size = 4) (hea : eblk.align = 4) (hep : eblk.perm = .rw)
    (hge : gz ≠ os0.errnoBlk)
    (hcell : TypedCell prog.tags m (.ptr hb hoff) (.int .u32))
    (H : ∀ m1 m2 m3,
      Sem.writeVal m gz (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) (.int .i32 0) = some m1 →
      Sem.writeVal m1 os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m2 →
      Sem.writeVal m2 hb hoff (.int .u32) (.int .u32 0) = some m3 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 4)
        { regs := gzLoadRegs1 gz bufPtr len hb hoff, stack := [], mem := m3, os := os }
        ((gzLoadBodyList inv meas).drop 5)) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzLoadRegs0 gz bufPtr len hb hoff, stack := [], mem := m, os := os }
      (annotateCStmt (gzLoadCfg inv meas) gzreadTU_fn_gz_load.body) := by
  dsimp only [gzreadTU_fn_gz_load, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzLoadCfg]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, List.any, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp only [decl_sz_int], by simp only [decl_al_int], rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  simp only [List.map_cons, List.map_nil, vcDeclList_reg_none_mk, vcDeclList_reg_expr_mk, vcDeclList_nil_mk]
  refine ⟨by simp only [decl_sz_int], by simp only [decl_al_int], rfl, vcExprR_gz_load_max ?_⟩
  dsimp only [CTy.stripConst]
  refine vcCast_u32 ⟨by simp only [decl_sz_int], by simp only [decl_al_int], rfl, ⟨_, rfl⟩, fun bv hbv => ?_⟩
  subst hbv
  -- `state->again = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by simp) (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) rfl ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsat (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)).1
    rfl rfl rfl (fun _ hp => by cases hp) (vcCast_i32 ⟨vst_int _, fun m1 hw1 hsat1 _ => ?_⟩)
  -- `errno = 0;`
  have heb1 : m1.blocks os0.errnoBlk = some eblk := (writeVal_blocks_ne hw1 (Ne.symm hge)).trans heb
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_errno h rfl rfl ?_
  rw [vcExprR_lit_mk]
  refine vcAssignPlaceFinish_errno_i32 heb1 hes hea hep (fun _ hp => by cases hp) fun m2 hw2 => ?_
  -- `*have = 0;`
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_deref_reg rfl (by simp) rfl ?_
  rw [vcExprR_lit_mk]
  refine vcAssignPlaceFinish_u32_of_i32 (TypedCell.of_writeVal hw2 (TypedCell.of_writeVal hw1 hcell))
    (fun _ hp => by cases hp) fun m3 hw3 => ?_
  dsimp only
  exact H m1 m2 m3 hw1 hw2 hw3

end Zlib.Proof
