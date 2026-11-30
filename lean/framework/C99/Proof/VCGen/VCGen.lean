import C99.Proof.VCGen.AnnAST

/-!
# Verified Functional CPS VCGen (`C99.Proof.VCGen.VCGen`)

Pure functional verification condition generator for C99 (`vcExprR`, `vcStmt`,
`vcFn`) inspired by Verus VIR-to-SMT passification, proved 100% sound inside
Lean's kernel against `C99.Sem.WPTerm` (`C99.Proof.WP`). Zero `MetaM` stepping
tactics, zero axioms, 100% zlib-agnostic.
-/

namespace C99.Proof.VCGen

open C99 C99.Sem C99.Proof

theorem writePlace_rval_cast {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {v cv : Val} {vty : CTy}
    (ht : ValScalarTyped ty cv)
    (hc : Sem.castVal m ty v = some cv)
    (hw : Sem.writeVal m b off ty cv = some m') :
    Sem.writePlace tags m b off ty (.rval v vty) = some (.rval cv ty, m') := by
  unfold Sem.writePlace
  unfold ValScalarTyped at ht
  cases hu : ty.unqual <;> simp [hu] at ht
  all_goals simp [hc, hw, bind, Option.bind, pure, Pure.pure]

theorem castVal_of_blocks_agree {m1 m2 : Mem} {target : CTy} {v cv : Val}
    (hagree : ∀ b blk, m1.blocks b = some blk → m2.blocks b = some blk)
    (hc : Sem.castVal m1 target v = some cv) :
    Sem.castVal m2 target v = some cv := by
  unfold Sem.castVal at hc ⊢
  dsimp only at hc ⊢
  by_cases hv : target.unqual.isVoid = true
  · simp only [hv, ↓reduceIte] at hc ⊢; exact hc
  · have hvf : target.unqual.isVoid = false := Bool.eq_false_iff.mpr hv
    simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    cases hk : target.unqual.intKind? with
    | none => simp only [hk] at hc ⊢; exact hc
    | some k =>
      simp only [hk] at hc ⊢
      cases v with
      | ptr b off =>
        dsimp only at hc ⊢
        unfold Mem.addrOf at hc ⊢
        cases hb : m1.blocks b with
        | none => simp [hb] at hc
        | some blk =>
          simp only [hb] at hc
          rw [hagree b blk hb]
          exact hc
      | _ => exact hc

/-! ## Modular Function Call Contracts (`CallSpec`, `SpecEnv`) -/

structure CallSpec (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) where
  sym : String
  paramTys : List CTy
  retTy : CTy
  pre : Mem → OSState → List Val → Prop
  post : Mem → OSState → List Val → Val → Mem → OSState → Prop
  pre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} (bs : List BlockId),
    m_clean.nextBlock ≤ m.nextBlock →
    (∀ b ∈ bs, m_clean.blocks b = none) →
    (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
    pre m_clean os args → pre m os args
  post_stack : ∀ {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState},
    post m os args rv m' os' →
    m.nextBlock ≤ m'.nextBlock ∧
    ∀ b blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk
  post_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (bs : List BlockId),
    m_clean.nextBlock ≤ m.nextBlock →
    (∀ b ∈ bs, m_clean.blocks b = none) →
    (∀ b ∈ bs, b < m.nextBlock) →
    (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
    post m os args rv m_after os' →
    post m_clean os args rv (dropBlks m_after bs) os'
  sound : ∀ {s : RunState} {fnTy : CTy} {argVals : List (Val × CTy)} {args : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop},
    Sem.stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k) →
    fnTy.unqual = .fnPtr retTy paramTys false →
    Sem.coerceCallArgs m paramTys false argVals = some args →
    pre m os args →
    (∀ rv m' os', post m os args rv m' os' →
      WPTerm prog cfg ext Q (.running (.expr (.ret (.rval rv retTy) fs) ctx []) env blks m' os' k)) →
    WPTerm prog cfg ext Q s

abbrev SpecEnv (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) :=
  String → Option (CallSpec prog cfg ext)

/-! ## Pure Functional Expression VCGen (`vcExprR`) -/

def isFnCTy : CTy → Bool
  | t => match t.unqual with | .fnPtr .. => true | _ => false

def isScalarPlaceTy : CTy → Bool
  | t => match t.unqual with
    | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ => true
    | _ => false

def isNonAggRvalTy : CTy → Bool
  | t => match t.unqual with
    | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ | .array _ _ => false
    | _ => true

def vcBranch (v : Val) (Kt Kf : Prop) : Prop :=
  match vcTruthy v with
  | some P => (P → Kt) ∧ (¬ P → Kf)
  | none => False

def vcUnary (op : UnOp) (v : Val) (K : Val → CTy → Prop) : Prop :=
  match v with
  | .int k bv =>
    let u := vcIntUnOp op k bv
    u.1 ∧ K u.2.1 u.2.2
  | _ =>
    match Sem.evalUnary op v with
    | some (rv, rt) => K rv rt
    | none => False

def vcCast (m : Mem) (target : CTy) (v : Val) (K : Val → CTy → Prop) : Prop :=
  match vcPureCast? target v with
  | some rv => K rv target
  | none =>
    match Sem.castVal m target v with
    | some rv => K rv target
    | none => False

def vcBinary (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (op : BinOp) (v1 : Val) (t1 : CTy) (v2 : Val) (t2 : CTy) (K : Val → CTy → Prop) : Prop :=
  match v1, v2, t1.intKind?, t2.intKind? with
  | .int k1 bv1, .int k2 bv2, some k1', some k2' =>
    if _ : k1 = k1' ∧ k2 = k2' then
      let b := vcIntBinOp op k1 bv1 k2 bv2
      b.1 ∧ K b.2.1 b.2.2
    else False
  | _, _, _, _ =>
    if (t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) && (op == .eq || op == .ne) then
      match vcPtrEqBool? v1 v2 with
      | some eq =>
        let b := if op == .eq then eq else !eq
        K (.int .i32 (if b then 1 else 0)) (.int .i32)
      | none => False
    else
      match Sem.applyBinary cfg tags m op v1 t1 v2 t2 with
      | some (rv, rt) => K rv rt
      | none => False

def vcReadHeapPlace (prog : Prog) (s : SymState) (mv : List String)
    (mh : List (BlockId × Int64 × Nat)) (b : BlockId) (off : Int64) (ty : CTy)
    (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) : Prop :=
  match ty.unqual with
  | .array _ _ => K (.ptr b off) ty.decay s mv mh
  | _ =>
    isNonAggRvalTy ty ∧
    (∃ blk, s.mem.blocks b = some blk) ∧
    (∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ off.toInt ∨
      off.toInt + (sizeofTy prog.tags ty : Int) ≤ p.2.1.toInt) ∧
    match Sem.readVal prog.tags s.mem b off ty with
    | some rv => K rv ty.decay s mv mh
    | none => False

def vcAssignArrowFinish (prog : Prog) (cfg : PointerConfig) (op : AssignOp)
    (s : SymState) (mv : List String) (mh : List (BlockId × Int64 × Nat))
    (b : BlockId) (off : Int64) (fty : CTy) (rval : Val) (rty : CTy)
    (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) : Prop :=
  let sz := sizeofTy prog.tags fty
  (∃ blk, s.mem.blocks b = some blk) ∧
  (∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ off.toInt ∨ off.toInt + (sz : Int) ≤ p.2.1.toInt) ∧
  match Sem.assignOpToBin? op with
  | none =>
    vcCast s.mem fty rval fun cv _ =>
      ValScalarTyped fty cv ∧
      match Sem.writeVal s.mem b off fty cv with
      | some m' => K cv fty { s with mem := m' } mv ((b, off, sz) :: mh)
      | none => False
  | some bop =>
    match Sem.readVal prog.tags s.mem b off fty with
    | none => False
    | some oldV =>
      vcBinary cfg prog.tags s.mem bop oldV fty rval rty fun rawV _ =>
        vcCast s.mem fty rawV fun cv _ =>
          ValScalarTyped fty cv ∧
          match Sem.writeVal s.mem b off fty cv with
          | some m' => K cv fty { s with mem := m' } mv ((b, off, sz) :: mh)
          | none => False

def vcBindVal (v : Val) (K : Val → Prop) : Prop :=
  match v with
  | .int k bv => ∀ bv' : BitVec k.bits, bv' = bv → K (.int k bv')
  | .ptr b off => ∀ off' : Int64, off' = off → K (.ptr b off')
  | _ => K v

theorem vcBindVal_elim {v : Val} {K : Val → Prop} (h : vcBindVal v K) : K v := by
  cases v with
  | int k bv => exact h bv rfl
  | ptr b off => exact h off rfl
  | _ => exact h

def vcIncDecHeapFinish (prog : Prog) (cfg : PointerConfig) (op : IncDecOp)
    (s : SymState) (mv : List String) (mh : List (BlockId × Int64 × Nat))
    (b : BlockId) (off : Int64) (lty : CTy)
    (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) : Prop :=
  let sz := sizeofTy prog.tags lty
  let d : Int := match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1
  (∃ blk, s.mem.blocks b = some blk) ∧
  (∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ off.toInt ∨ off.toInt + (sz : Int) ≤ p.2.1.toInt) ∧
  match Sem.readVal prog.tags s.mem b off lty with
  | none => False
  | some oldV =>
    vcBinary cfg prog.tags s.mem .add oldV lty
      (.int .i32 (BitVec.ofInt IntKind.i32.bits d)) (.int .i32) fun newV _ =>
      ValScalarTyped lty newV ∧
      vcBindVal newV fun nv =>
        match Sem.writeVal s.mem b off lty nv with
        | some m' =>
          let retV := match op with | .preInc | .preDec => nv | _ => oldV
          K retV lty { s with mem := m' } mv ((b, off, sz) :: mh)
        | none => False

def StrLitPost (str : String) (m0 : Mem) (bid : BlockId) (m1 : Mem) : Prop :=
  m0.nextBlock ≤ bid ∧
  m1.nextBlock = bid + 1 ∧
  (∀ b, b ≠ bid → m1.blocks b = m0.blocks b) ∧
  ∃ base blk,
    m1.blocks bid = some blk ∧
    blk.size = str.utf8ByteSize + 1 ∧
    blk.perm = .ro ∧
    blk.kind = .global ∧
    blk.baseAddr = base ∧
    (∀ i, blk.bytes i = .byte ((str.toUTF8[i]?).getD 0))

mutual
def vcExprR {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig) (specs : SpecEnv prog cfg ext)
    (baseEnv : Env) (s : SymState) (mv : List String) (mh : List (BlockId × Int64 × Nat)) :
    CExpr → (Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) → Prop
  | .paren e, K => vcExprR prog cfg specs baseEnv s mv mh e K
  | .lit val k _ _ _, K => K (Sem.ofIntCast k val) (.int k) s mv mh
  | .strLit str, K =>
    str.utf8ByteSize + 1 < ptrDiffLimit ∧
    ∀ (bid : BlockId) (m1 : Mem),
      StrLitPost str s.mem bid m1 →
      K (.ptr bid 0) (.ptr (.const_ (.int .i8))) { s with mem := m1 } mv mh
  | .sizeOfTy ty, K => K (.int .u64 (BitVec.ofNat IntKind.u64.bits (sizeofTy prog.tags ty))) (.int .u64) s mv mh
  | .var x, K =>
    match s.regs.lookup x with
    | some (v, ty) =>
      isScalarPlaceTy ty ∧ x ∉ mv ∧ v ≠ .undef ∧ K v ty.decay s mv mh
    | none =>
      match baseEnv.lookup x with
      | some (b, ty) => vcReadHeapPlace prog s mv mh b 0 ty K
      | none =>
        match Sem.enumConst? prog.tags x with
        | some ev => baseEnv.lookup x = none ∧ K (Sem.ofIntCast .i32 ev) (.int .i32) s mv mh
        | none =>
          match prog.fnProtos x with
          | some (r, ps, va) => baseEnv.lookup x = none ∧ K (.fnPtr x) (.fnPtr r ps va) s mv mh
          | none => False
  | .unary op e, K =>
    vcExprR prog cfg specs baseEnv s mv mh e fun v _ s1 mv1 mh1 =>
      vcUnary op v fun rv rt => K rv rt s1 mv1 mh1
  | .cast target e, K =>
    vcExprR prog cfg specs baseEnv s mv mh e fun v _ s1 mv1 mh1 =>
      vcCast s1.mem target v fun cv _ => K cv target s1 mv1 mh1
  | .binary op l r, K =>
    vcExprR prog cfg specs baseEnv s mv mh l fun v1 t1 s1 mv1 mh1 =>
      vcExprR prog cfg specs baseEnv s1 mv1 mh1 r fun v2 t2 s2 mv2 mh2 =>
        vcBinary cfg prog.tags s2.mem op v1 t1 v2 t2 fun rv rt => K rv rt s2 mv2 mh2
  | .logAnd l r, K =>
    vcExprR prog cfg specs baseEnv s mv mh l fun v1 _ s1 mv1 mh1 =>
      vcBranch v1
        (vcExprR prog cfg specs baseEnv s1 [] [] r fun v2 _ s2 mv2 mh2 =>
          vcBranch v2 (K (.int .i32 1) (.int .i32) s2 mv2 mh2) (K (.int .i32 0) (.int .i32) s2 mv2 mh2))
        (K (.int .i32 0) (.int .i32) s1 mv1 mh1)
  | .logOr l r, K =>
    vcExprR prog cfg specs baseEnv s mv mh l fun v1 _ s1 mv1 mh1 =>
      vcBranch v1
        (K (.int .i32 1) (.int .i32) s1 mv1 mh1)
        (vcExprR prog cfg specs baseEnv s1 [] [] r fun v2 _ s2 mv2 mh2 =>
          vcBranch v2 (K (.int .i32 1) (.int .i32) s2 mv2 mh2) (K (.int .i32 0) (.int .i32) s2 mv2 mh2))
  | .cond c t f, K =>
    vcExprR prog cfg specs baseEnv s mv mh c fun vc _ s1 _ _ =>
      vcBranch vc
        (vcExprR prog cfg specs baseEnv s1 [] [] t K)
        (vcExprR prog cfg specs baseEnv s1 [] [] f K)
  | .comma l r, K =>
    vcExprR prog cfg specs baseEnv s mv mh l fun _ _ s1 _ _ =>
      vcExprR prog cfg specs baseEnv s1 [] [] r K
  | .deref e, K =>
    vcExprR prog cfg specs baseEnv s mv mh e fun p pty s1 mv1 mh1 =>
      match pty.unqual, p with
      | .ptr el, .ptr b off => vcReadHeapPlace prog s1 mv1 mh1 b off el K
      | _, _ => False
  | .addrOf (.var x), K =>
    match s.regs.lookup x with
    | none =>
      match baseEnv.lookup x with
      | some (b, ty) => K (.ptr b 0) (.ptr ty) s mv mh
      | none => False
    | some _ => False
  | .addrOf (.deref e), K =>
    vcExprR prog cfg specs baseEnv s mv mh e fun p pty s1 mv1 mh1 =>
      match pty.unqual, p with
      | .ptr el, .ptr b off => K (.ptr b off) (.ptr el) s1 mv1 mh1
      | _, _ => False
  | .addrOf (.index base idx), K =>
    vcExprR prog cfg specs baseEnv s mv mh base fun p pty s1 mv1 mh1 =>
      vcExprR prog cfg specs baseEnv s1 mv1 mh1 idx fun iv _ s2 mv2 mh2 =>
        match pty.unqual, Sem.valAsInt? iv with
        | .ptr el, some (_, idxInt) =>
          match Sem.evalPtrAdd cfg prog.tags s2.mem p el idxInt with
          | some (.ptr b off) => K (.ptr b off) (.ptr el) s2 mv2 mh2
          | _ => False
        | _, _ => False
  | .addrOf (.arrow base fld), K =>
    vcExprR prog cfg specs baseEnv s mv mh base fun p pty s1 mv1 mh1 =>
      match pty.unqual, p with
      | .ptr sty, .ptr b off =>
        match fieldLayout? prog.tags sty fld with
        | some (foff, fty) => K (.ptr b (Int64.ofInt (off.toInt + foff))) (.ptr fty) s1 mv1 mh1
        | none => False
      | _, _ => False
  | .index base idx, K =>
    vcExprR prog cfg specs baseEnv s mv mh base fun p pty s1 mv1 mh1 =>
      vcExprR prog cfg specs baseEnv s1 mv1 mh1 idx fun iv _ s2 mv2 mh2 =>
        match pty.unqual, Sem.valAsInt? iv with
        | .ptr el, some (_, idxInt) =>
          match Sem.evalPtrAdd cfg prog.tags s2.mem p el idxInt with
          | some (.ptr b off) => vcReadHeapPlace prog s2 mv2 mh2 b off el K
          | _ => False
        | _, _ => False
  | .arrow base fld, K =>
    vcExprR prog cfg specs baseEnv s mv mh base fun p pty s1 mv1 mh1 =>
      match pty.unqual, p with
      | .ptr sty, .ptr b off =>
        match fieldLayout? prog.tags sty fld with
        | some (foff, fty) =>
          vcReadHeapPlace prog s1 mv1 mh1 b (Int64.ofInt (off.toInt + foff)) fty K
        | none => False
      | _, _ => False
  | .incDec op (.var x), K =>
    match s.regs.lookup x with
    | some (oldV, lty) =>
      let d : Int := match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1
      x ∉ mv ∧ oldV ≠ .undef ∧ lty.isConst = false ∧
      vcBinary cfg prog.tags s.mem .add oldV lty (.int .i32 (BitVec.ofInt IntKind.i32.bits d)) (.int .i32) fun newV _ =>
        ValScalarTyped lty newV ∧
        vcBindVal newV fun nv =>
          let retV := match op with | .preInc | .preDec => nv | _ => oldV
          K retV lty { s with regs := s.regs.set x nv lty } (x :: mv) mh
    | none => False
  | .incDec op (.deref base), K =>
    vcExprR prog cfg specs baseEnv s mv mh base fun p pty s1 mv1 mh1 =>
      match pty.unqual, p with
      | .ptr el, .ptr b off =>
        isNonAggRvalTy el ∧ el.isConst = false ∧ vcIncDecHeapFinish prog cfg op s1 mv1 mh1 b off el K
      | _, _ => False
  | .incDec op (.index base idx), K =>
    vcExprR prog cfg specs baseEnv s mv mh base fun p pty s1 mv1 mh1 =>
      vcExprR prog cfg specs baseEnv s1 mv1 mh1 idx fun iv _ s2 mv2 mh2 =>
        match pty.unqual, Sem.valAsInt? iv with
        | .ptr el, some (_, idxInt) =>
          match Sem.evalPtrAdd cfg prog.tags s2.mem p el idxInt with
          | some (.ptr b off) =>
            isNonAggRvalTy el ∧ el.isConst = false ∧ vcIncDecHeapFinish prog cfg op s2 mv2 mh2 b off el K
          | _ => False
        | _, _ => False
  | .incDec op (.arrow base fld), K =>
    vcExprR prog cfg specs baseEnv s mv mh base fun p pty s1 mv1 mh1 =>
      match pty.unqual, p with
      | .ptr sty, .ptr b off =>
        match fieldLayout? prog.tags sty fld with
        | some (foff, fty) =>
          isNonAggRvalTy fty ∧ fty.isConst = false ∧
          vcIncDecHeapFinish prog cfg op s1 mv1 mh1 b (Int64.ofInt (off.toInt + foff)) fty K
        | none => False
      | _, _ => False
  | .assign op (.var x) rhs, K =>
    match s.regs.lookup x with
    | none => False
    | some (_, lty) =>
      vcExprR prog cfg specs baseEnv s mv mh rhs fun rval rty s1 mv1 mh1 =>
        x ∉ mv1 ∧ lty.isConst = false ∧
        match s1.regs.lookup x with
        | none => False
        | some (oldV, lty1) =>
          lty1 = lty ∧
          match Sem.assignOpToBin? op with
          | none =>
            vcCast s1.mem lty rval fun cv _ =>
              ValScalarTyped lty cv ∧
              vcBindVal cv fun nv =>
                K nv lty { s1 with regs := s1.regs.set x nv lty } (x :: mv1) mh1
          | some bop =>
            oldV ≠ .undef ∧
            vcBinary cfg prog.tags s1.mem bop oldV lty rval rty fun rawV _ =>
              vcCast s1.mem lty rawV fun cv _ =>
                ValScalarTyped lty cv ∧
                vcBindVal cv fun nv =>
                  K nv lty { s1 with regs := s1.regs.set x nv lty } (x :: mv1) mh1
  | .assign op (.deref base) rhs, K =>
    vcExprR prog cfg specs baseEnv s mv mh base fun p pty s1 mv1 mh1 =>
      match pty.unqual, p with
      | .ptr el, .ptr b off =>
        vcExprR prog cfg specs baseEnv s1 mv1 mh1 rhs fun rval rty s2 mv2 mh2 =>
          vcAssignArrowFinish prog cfg op s2 mv2 mh2 b off el rval rty K
      | _, _ => False
  | .assign op (.index base idx) rhs, K =>
    vcExprR prog cfg specs baseEnv s mv mh base fun p pty s1 mv1 mh1 =>
      vcExprR prog cfg specs baseEnv s1 mv1 mh1 idx fun iv _ s2 mv2 mh2 =>
        match pty.unqual, Sem.valAsInt? iv with
        | .ptr el, some (_, idxInt) =>
          match Sem.evalPtrAdd cfg prog.tags s2.mem p el idxInt with
          | some (.ptr b off) =>
            vcExprR prog cfg specs baseEnv s2 mv2 mh2 rhs fun rval rty s3 mv3 mh3 =>
              vcAssignArrowFinish prog cfg op s3 mv3 mh3 b off el rval rty K
          | _ => False
        | _, _ => False
  | .assign op (.arrow base fld) rhs, K =>
    vcExprR prog cfg specs baseEnv s mv mh base fun p pty s1 mv1 mh1 =>
      match pty.unqual, p with
      | .ptr sty, .ptr b off =>
        match fieldLayout? prog.tags sty fld with
        | some (foff, fty) =>
          vcExprR prog cfg specs baseEnv s1 mv1 mh1 rhs fun rval rty s2 mv2 mh2 =>
            vcAssignArrowFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (off.toInt + foff)) fty rval rty K
        | none => False
      | _, _ => False
  | .call (.var fnName) args, K =>
    match specs fnName with
    | none => False
    | some spec =>
      spec.sym = fnName ∧
      s.regs.lookup fnName = none ∧
      baseEnv.lookup fnName = none ∧
      Sem.enumConst? prog.tags fnName = none ∧
      prog.fnProtos fnName = some (spec.retTy, spec.paramTys, false) ∧
      vcCallArgs prog cfg specs baseEnv s mv mh args [] fun sArgs argVals =>
        match Sem.coerceCallArgs sArgs.mem spec.paramTys false argVals with
        | some coerced =>
          spec.pre sArgs.mem sArgs.os coerced ∧
          ∀ rv m' os', spec.post sArgs.mem sArgs.os coerced rv m' os' →
            K rv spec.retTy { sArgs with mem := m', os := os' } [] []
        | none => False
  | .call fn args, K =>
    vcExprR prog cfg specs baseEnv s mv mh fn fun fv fty s1 mv1 mh1 =>
      match fv with
      | .fnPtr sym =>
        match specs sym with
        | none => False
        | some spec =>
          spec.sym = sym ∧
          fty.unqual = .fnPtr spec.retTy spec.paramTys false ∧
          vcCallArgs prog cfg specs baseEnv s1 mv1 mh1 args [] fun sArgs argVals =>
            match Sem.coerceCallArgs sArgs.mem spec.paramTys false argVals with
            | some coerced =>
              spec.pre sArgs.mem sArgs.os coerced ∧
              ∀ rv m' os', spec.post sArgs.mem sArgs.os coerced rv m' os' →
                K rv spec.retTy { sArgs with mem := m', os := os' } [] []
            | none => False
      | _ => False
  | _, _ => False
termination_by e => sizeOf e

def vcCallArgs {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig) (specs : SpecEnv prog cfg ext)
    (baseEnv : Env) (s : SymState) (mv : List String) (mh : List (BlockId × Int64 × Nat)) :
    List CExpr → List (Val × CTy) → (SymState → List (Val × CTy) → Prop) → Prop
  | [], done, K => K s done
  | arg :: rest, done, K =>
    vcExprR prog cfg specs baseEnv s mv mh arg fun v ty s1 mv1 mh1 =>
      vcCallArgs prog cfg specs baseEnv s1 mv1 mh1 rest (done ++ [(v, ty)]) K
termination_by args => sizeOf args
end

/-! ## Pure Functional Statement VCGen (`vcStmt`, `vcFn`) -/

structure ContPost where
  normal : SymState → Prop
  onBreak : SymState → Prop
  onContinue : SymState → Prop
  onReturn : Val → Mem → OSState → Prop

def vcDeclList {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig) (specs : SpecEnv prog cfg ext)
    (baseEnv : Env) (k : ContPost) : List VarDecl → SymState → Prop
  | [], s => k.normal s
  | d :: rest, s =>
    if d.isStatic then vcDeclList prog cfg specs baseEnv k rest s
    else match d.init? with
    | none =>
      max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit ∧
      0 < max 1 (alignofTy prog.tags d.ty) ∧
      vcDeclList prog cfg specs baseEnv k rest { s with regs := (d.name, .undef, d.ty) :: s.regs }
    | some (.expr e) =>
      vcExprR prog cfg specs baseEnv s [] [] e fun rv _ s1 _ _ =>
        vcCast s1.mem d.ty.stripConst rv fun cv _ =>
          max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit ∧
          0 < max 1 (alignofTy prog.tags d.ty) ∧
          ValScalarTyped d.ty cv ∧
          vcBindVal cv fun v0 =>
            vcDeclList prog cfg specs baseEnv k rest { s1 with regs := (d.name, v0, d.ty) :: s1.regs }
    | some _ => False

mutual
def vcStmt {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig) (specs : SpecEnv prog cfg ext)
    (baseEnv : Env) (retTy : CTy) (k : ContPost) (s : SymState) : AnnStmt → Prop
  | .nop => k.normal s
  | .expr e => vcExprR prog cfg specs baseEnv s [] [] e fun _ _ s1 _ _ => k.normal s1
  | .decl d => vcDeclList prog cfg specs baseEnv k [d] s
  | .decls ds => vcDeclList prog cfg specs baseEnv k ds s
  | .block [] => k.normal s
  | .block ss =>
    let len0 := s.regs.length
    let kBlk : ContPost :=
      { normal := fun s' => k.normal { s' with regs := s'.regs.drop (s'.regs.length - len0) }
        onBreak := fun s' => k.onBreak { s' with regs := s'.regs.drop (s'.regs.length - len0) }
        onContinue := fun s' => k.onContinue { s' with regs := s'.regs.drop (s'.regs.length - len0) }
        onReturn := k.onReturn }
    vcStmtList prog cfg specs baseEnv retTy kBlk s ss
  | .ifStmt c t f? =>
    vcExprR prog cfg specs baseEnv s [] [] c fun vc _ s1 _ _ =>
      vcBranch vc
        (vcStmt prog cfg specs baseEnv retTy k s1 t)
        (match f? with | some f => vcStmt prog cfg specs baseEnv retTy k s1 f | none => k.normal s1)
  | .ifJoin c t f? J =>
    vcExprR prog cfg specs baseEnv s [] [] c fun vc _ s1 _ _ =>
      let kJoin : ContPost := { k with normal := J }
      vcBranch vc
        (vcStmt prog cfg specs baseEnv retTy kJoin s1 t)
        (match f? with | some f => vcStmt prog cfg specs baseEnv retTy kJoin s1 f | none => J s1) ∧
      (∀ s2, J s2 → k.normal s2)
  | .whileLoop c body Inv meas =>
    Inv s (meas s) s ∧
    ∀ n s1, Inv s n s1 →
      vcExprR prog cfg specs baseEnv s1 [] [] c fun vc _ s2 _ _ =>
        vcBranch vc
          (vcStmt prog cfg specs baseEnv retTy
            { normal := fun s3 => meas s3 < n ∧ Inv s (meas s3) s3
              onBreak := k.normal
              onContinue := fun s3 => meas s3 < n ∧ Inv s (meas s3) s3
              onReturn := k.onReturn }
            s2 body)
          (k.normal s2)
  | .doWhileLoop body c Inv meas =>
    Inv s (meas s) s ∧
    ∀ n s1, Inv s n s1 →
      let afterBody := fun s2 =>
        vcExprR prog cfg specs baseEnv s2 [] [] c fun vc _ s3 _ _ =>
          vcBranch vc
            (meas s3 < n ∧ Inv s (meas s3) s3)
            (k.normal s3)
      vcStmt prog cfg specs baseEnv retTy
        { normal := afterBody
          onBreak := k.normal
          onContinue := afterBody
          onReturn := k.onReturn }
        s1 body
  | .forLoop init? cond? step? body Inv meas =>
    let loopFrom := fun (s0 : SymState) =>
      Inv s0 (meas s0) s0 ∧
      ∀ n s1, Inv s0 n s1 →
        let stepCheck := fun (s3 : SymState) =>
          match step? with
          | none => meas s3 < n ∧ Inv s0 (meas s3) s3
          | some stp =>
            vcExprR prog cfg specs baseEnv s3 [] [] stp fun _ _ s4 _ _ =>
              meas s4 < n ∧ Inv s0 (meas s4) s4
        let kBody : ContPost :=
          { normal := stepCheck
            onBreak := k.normal
            onContinue := stepCheck
            onReturn := k.onReturn }
        match cond? with
        | none => vcStmt prog cfg specs baseEnv retTy kBody s1 body
        | some c =>
          vcExprR prog cfg specs baseEnv s1 [] [] c fun vc _ s2 _ _ =>
            vcBranch vc
              (vcStmt prog cfg specs baseEnv retTy kBody s2 body)
              (k.normal s2)
    match init? with
    | none => loopFrom s
    | some init => vcExprR prog cfg specs baseEnv s [] [] init fun _ _ s0 _ _ => loopFrom s0
  | .switchStmt scrut body =>
    vcExprR prog cfg specs baseEnv s [] [] scrut fun v _ s1 _ _ =>
      ∃ k_int iv, Sem.valAsInt? v = some (k_int, iv) ∧
        match htgt : AnnStmt.findSwitchAnnTarget iv body with
        | none =>
          Sem.findSwitchTarget iv body.erase = none ∧ k.normal s1
        | some tgt =>
          have _hlt : sizeOf tgt < sizeOf body := AnnStmt.findSwitchAnnTarget_sizeOf_lt htgt
          Sem.findSwitchTarget iv body.erase = some tgt.erase ∧
          vcStmt prog cfg specs baseEnv retTy { k with onBreak := k.normal } s1 tgt
  | .caseStmt _ body => vcStmt prog cfg specs baseEnv retTy k s body
  | .defaultStmt body => vcStmt prog cfg specs baseEnv retTy k s body
  | .breakStmt => k.onBreak s
  | .continueStmt => k.onContinue s
  | .returnStmt none => retTy.isVoid = true ∧ k.onReturn .void s.mem s.os
  | .returnStmt (some e) =>
    vcExprR prog cfg specs baseEnv s [] [] e fun rv _ s1 _ _ =>
      if retTy.isVoid then k.onReturn .void s1.mem s1.os
      else vcCast s1.mem retTy rv fun cv _ => k.onReturn cv s1.mem s1.os
termination_by stmt => sizeOf stmt

def vcStmtList {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig) (specs : SpecEnv prog cfg ext)
    (baseEnv : Env) (retTy : CTy) (k : ContPost) (s : SymState) : List AnnStmt → Prop
  | [] => k.normal s
  | [hd] => vcStmt prog cfg specs baseEnv retTy k s hd
  | hd :: tl =>
    let kRest : ContPost :=
      { k with normal := fun s1 => vcStmtList prog cfg specs baseEnv retTy k s1 tl }
    vcStmt prog cfg specs baseEnv retTy kRest s hd
termination_by ss => sizeOf ss
end

def vcFn {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig) (specs : SpecEnv prog cfg ext)
    (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop) : Prop :=
  ∀ m os args,
    (∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2) →
    args.length = fn.params.length →
    pre m os args →
    vcStmt prog cfg specs (prog.fnStatics fn.name ++ prog.globalEnv) fn.retTy
      { normal := fun s' =>
          if fn.retTy.isVoid then post m os args .void s'.mem s'.os
          else post m os args .undef s'.mem s'.os
        onBreak := fun _ => False
        onContinue := fun _ => False
        onReturn := fun rv m' os' => post m os args rv m' os' }
      { regs := (fn.params.zip args).reverse.map (fun (p, v) => (p.name, v, p.ty))
        mem := m
        os := os }
      annBody

/-! ## Expression Soundness (`vcExprR_sound`) -/

theorem SlotsMatch.lookup_none {tags : TypeEnv} {m : Mem} {slots : List FrameSlot} {regs : RegEnv}
    (hm : SlotsMatch tags m slots regs) {baseEnv : Env} {x : String}
    (hl : regs.lookup x = none) :
    (slotsEnv slots baseEnv).lookup x = baseEnv.lookup x := by
  induction hm with
  | nil => rfl
  | @cons sl y ov oty restS restR hn ht hblk hrd _ ih =>
    subst y oty
    by_cases hname : (sl.name == x) = true
    · simp [RegEnv.lookup_cons, hname] at hl
    · have hnf : (sl.name == x) = false := Bool.eq_false_iff.mpr hname
      simp only [RegEnv.lookup_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hl
      have hne : x ≠ sl.name := fun heq => hname (heq ▸ beq_self_eq_true x)
      have hxf : (x == sl.name) = false := beq_false_of_ne hne
      simpa [slotsEnv, List.lookup, hxf] using ih hl

theorem Refines.lookup_none {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m) {x : String}
    (hl : s.regs.lookup x = none) :
    env.lookup x = baseEnv.lookup x := by
  rw [hr.env_eq]
  exact hr.slots_match.lookup_none hl

theorem vcBranch_elim {v : Val} {Kt Kf : Prop} (h : vcBranch v Kt Kf) :
    ∃ b : Bool, Sem.isTruthy v = some b ∧ (b = true → Kt) ∧ (b = false → Kf) := by
  unfold vcBranch at h
  cases hvt : vcTruthy v with
  | none => simp [hvt] at h
  | some P =>
    simp only [hvt] at h
    by_cases hP : P
    · exact ⟨true, (isTruthy_some_true_iff hvt).mpr hP, (fun _ => h.1 hP),
        (fun hf => False.elim (by cases hf))⟩
    · exact ⟨false, (isTruthy_some_false_iff hvt).mpr hP,
        (fun ht => False.elim (by cases ht)), (fun _ => h.2 hP)⟩

theorem vcUnary_sound {op : UnOp} {v : Val} {K : Val → CTy → Prop} (h : vcUnary op v K) :
    ∃ rv rt, Sem.evalUnary op v = some (rv, rt) ∧ K rv rt := by
  unfold vcUnary at h
  cases v with
  | int k bv => exact ⟨_, _, vcIntUnOp_sound op k bv h.1, h.2⟩
  | null | ptr _ _ | fnPtr _ | undef | vaList _ | void =>
    cases he : Sem.evalUnary op _ <;> simp [he] at h
    exact ⟨_, _, rfl, h⟩

theorem vcCast_sound {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {target : CTy} {v : Val} {K : Val → CTy → Prop} (h : vcCast s.mem target v K) :
    ∃ cv, Sem.castVal m target v = some cv ∧ K cv target := by
  unfold vcCast at h
  cases hc : vcPureCast? target v with
  | some rv =>
    simp only [hc] at h
    exact ⟨rv, vcPureCast?_sound m hc, h⟩
  | none =>
    simp only [hc] at h
    cases hs : Sem.castVal s.mem target v with
    | none => simp [hs] at h
    | some rv =>
      simp only [hs] at h
      exact ⟨rv, hr.castVal_mem hs, h⟩

private theorem vcBinaryFallback_sound {cfg : PointerConfig} {tags : TypeEnv} {baseEnv : Env}
    {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {op : BinOp} {v1 : Val} {t1 : CTy} {v2 : Val} {t2 : CTy} {K : Val → CTy → Prop}
    (h : (if (t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) && (op == .eq || op == .ne) then
      match vcPtrEqBool? v1 v2 with
      | some eq =>
        let b := if op == .eq then eq else !eq
        K (.int .i32 (if b then 1 else 0)) (.int .i32)
      | none => False
    else
      match Sem.applyBinary cfg tags s.mem op v1 t1 v2 t2 with
      | some (rv, rt) => K rv rt
      | none => False)) :
    ∃ rv rt, Sem.applyBinary cfg tags m op v1 t1 v2 t2 = some (rv, rt) ∧ K rv rt := by
  by_cases hc : ((t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) && (op == .eq || op == .ne)) = true
  · simp only [hc, ↓reduceIte] at h
    rcases Bool.and_eq_true _ _ |>.mp hc with ⟨htp, hop_b⟩
    cases hp : vcPtrEqBool? v1 v2 with
    | none => simp [hp] at h
    | some eq =>
      simp only [hp] at h
      have hop : op = .eq ∨ op = .ne := by cases op <;> simp at hop_b <;> simp
      have hcmp := evalPtrCmp_eq_of_vcPtrEqBool? m hop hp
      have hbin : Sem.applyBinary cfg tags m op v1 t1 v2 t2 =
          some (.int .i32 (if (if op == .eq then eq else !eq) then 1 else 0), .int .i32) := by
        have hif : Sem.applyBinary cfg tags m op v1 t1 v2 t2 =
            (Sem.evalPtrCmp m op v1 v2).map (·, .int .i32) := by
          unfold Sem.applyBinary
          simp only [Bool.or_eq_true] at htp
          rcases htp with ((h1 | h2) | h3) | h4
          · simp only [h1, Bool.true_or, ↓reduceIte]; rcases hop with rfl | rfl <;> rfl
          · simp only [h2, Bool.true_or, Bool.or_true, ↓reduceIte]; rcases hop with rfl | rfl <;> rfl
          · cases hu : t1.unqual <;> simp only [isFnCTy, hu] at h3 <;> try cases h3
            simp only [hu, Bool.true_or, Bool.or_true, ↓reduceIte]
            rcases hop with rfl | rfl <;> rfl
          · cases hu : t2.unqual <;> simp only [isFnCTy, hu] at h4 <;> try cases h4
            simp only [hu, Bool.or_true, ↓reduceIte]
            rcases hop with rfl | rfl <;> rfl
        rw [hif, hcmp]
        rcases hop with rfl | rfl <;> rfl
      exact ⟨_, _, hbin, h⟩
  · have hcf : ((t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) && (op == .eq || op == .ne)) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
    cases ha : Sem.applyBinary cfg tags s.mem op v1 t1 v2 t2 with
    | none => simp [ha] at h
    | some p =>
      simp only [ha] at h
      exact ⟨p.1, p.2, hr.applyBinary_mem ha, h⟩

theorem vcBinary_sound {cfg : PointerConfig} {tags : TypeEnv} {baseEnv : Env}
    {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur outer s env blks m)
    {op : BinOp} {v1 : Val} {t1 : CTy} {v2 : Val} {t2 : CTy} {K : Val → CTy → Prop}
    (h : vcBinary cfg tags s.mem op v1 t1 v2 t2 K) :
    ∃ rv rt, Sem.applyBinary cfg tags m op v1 t1 v2 t2 = some (rv, rt) ∧ K rv rt := by
  unfold vcBinary at h
  split at h
  · next k1 bv1 k2 bv2 k1' k2' hk1 hk2 =>
    dsimp only at h
    by_cases heq : k1 = k1' ∧ k2 = k2'
    · simp only [heq] at h
      have ht1 : t1.intKind? = some k1 := heq.1 ▸ hk1
      have ht2 : t2.intKind? = some k2 := heq.2 ▸ hk2
      exact ⟨_, _, vcIntBinOp_sound ht1 ht2 h.1, h.2⟩
    · simp only [heq] at h; cases h
  · exact vcBinaryFallback_sound hr h

theorem vcReadHeapPlace_sound {prog : Prog} {baseEnv : Env} {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {mods : ModSet}
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    (hm : ModsOK cur outer mv mh mods)
    {b : BlockId} {off : Int64} {ty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : vcReadHeapPlace prog s mv mh b off ty K) :
    ∃ rv, Sem.readPlace prog.tags m mods .rval b off ty = some (.rval rv ty.decay) ∧ K rv ty.decay s mv mh := by
  unfold vcReadHeapPlace at h
  cases hu : ty.unqual with
  | array el len =>
    simp only [hu] at h
    refine ⟨.ptr b off, ?_, h⟩
    unfold Sem.readPlace
    rw [hu]
  | int _ | enumTy _ _ | ptr _ | fnPtr _ _ _ | vaList | void | const_ _ | typedef _ _
  | bitField _ _ _ | bool | flt _ | aligned _ _ | atomic _ | int128 _ | vector _ _ =>
    simp only [hu] at h
    rcases h with ⟨_, ⟨blk, hbm⟩, hdisj, hrv⟩
    obtain ⟨hb_not, _, hrd_eq⟩ := hr.read_mem (off := off) (ty := ty) hbm
    have hnc := hm.no_conflict_heap hb_not off (sizeofTy prog.tags ty) hdisj
    cases hrd : Sem.readVal prog.tags s.mem b off ty with
    | none => simp [hrd] at hrv
    | some rv =>
      simp only [hrd] at hrv
      refine ⟨rv, ?_, hrv⟩
      unfold Sem.readPlace
      rw [hu]
      simp only [hnc, Bool.not_false, guard_true, hrd_eq, hrd, bind, Option.bind, Option.map_some]
  | structTy _ | unionTy _ | anonStruct _ | anonUnion _ =>
    simp only [hu, isNonAggRvalTy] at h
    cases h.1

theorem vcAssignArrowFinish_sound {prog : Prog} {cfg : PointerConfig} {baseEnv : Env}
    {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {mods : ModSet}
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    (hm : ModsOK cur outer mv mh mods)
    {op : AssignOp} {b : BlockId} {off : Int64} {fty : CTy} {rval : Val} {rty : CTy}
    {fs : List ExprFrame}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : vcAssignArrowFinish prog cfg op s mv mh b off fty rval rty K) :
    ∃ rv rt s' mv' mh' m' mods',
      Sem.stepExprPure prog cfg env m mods (.ret (.rval rval rty) (.assignRhsF op b off fty :: fs)) =
        some (.ret (.rval rv rt) fs, m', mods') ∧
      s'.os = s.os ∧
      Refines prog.tags baseEnv cur outer s' env blks m' ∧
      ModsOK cur outer mv' mh' mods' ∧
      K rv rt s' mv' mh' := by
  rcases h with ⟨⟨blk, hbm⟩, hdisj, hbody⟩
  obtain ⟨hb_not, _, hrd_eq⟩ := hr.read_mem (off := off) (ty := fty) hbm
  have hnc := hm.no_conflict_heap hb_not off (sizeofTy prog.tags fty) hdisj
  have hm_cons := hm.cons_heap hb_not off (sizeofTy prog.tags fty)
  cases hop : Sem.assignOpToBin? op with
  | none =>
    simp only [hop] at hbody
    obtain ⟨cv, hcast, ht, hwbody⟩ := vcCast_sound hr hbody
    cases hw : Sem.writeVal s.mem b off fty cv with
    | none => simp [hw] at hwbody
    | some m_clean' =>
      simp only [hw] at hwbody
      obtain ⟨m', _, hwm', _, hr'⟩ := hr.write_mem hw
      have hwp : Sem.writePlace prog.tags m b off fty (.rval rval rty) = some (.rval cv fty, m') :=
        writePlace_rval_cast ht hcast hwm'
      refine ⟨cv, fty, { s with mem := m_clean' }, mv, (b, off, sizeofTy prog.tags fty) :: mh,
        m', ⟨b, off, sizeofTy prog.tags fty⟩ :: mods, ?_, rfl, hr', hm_cons, hwbody⟩
      unfold Sem.stepExprPure
      simp only [hnc, Bool.not_false, guard_true, hop, hwp, bind, Option.bind, pure, Pure.pure]
  | some bop =>
    simp only [hop] at hbody
    cases hrd : Sem.readVal prog.tags s.mem b off fty with
    | none => simp [hrd] at hbody
    | some oldV =>
      simp only [hrd] at hbody
      obtain ⟨rawV, rawTy, hbin, hcastVC⟩ := vcBinary_sound hr hbody
      obtain ⟨cv, hcast, ht, hwbody⟩ := vcCast_sound hr hcastVC
      cases hw : Sem.writeVal s.mem b off fty cv with
      | none => simp [hw] at hwbody
      | some m_clean' =>
        simp only [hw] at hwbody
        obtain ⟨m', _, hwm', _, hr'⟩ := hr.write_mem hw
        have hwp : Sem.writePlace prog.tags m b off fty (.rval rawV fty) = some (.rval cv fty, m') :=
          writePlace_rval_cast ht hcast hwm'
        refine ⟨cv, fty, { s with mem := m_clean' }, mv, (b, off, sizeofTy prog.tags fty) :: mh,
          m', ⟨b, off, sizeofTy prog.tags fty⟩ :: mods, ?_, rfl, hr', hm_cons, hwbody⟩
        unfold Sem.stepExprPure
        simp only [hnc, Bool.not_false, guard_true, hop, hrd_eq, hrd, hbin, hwp,
          bind, Option.bind, pure, Pure.pure]

theorem vcIncDecHeapFinish_sound {prog : Prog} {cfg : PointerConfig} {baseEnv : Env}
    {cur : FrameScope} {outer : List FrameScope}
    {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {mods : ModSet}
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    (hm : ModsOK cur outer mv mh mods)
    {op : IncDecOp} {b : BlockId} {off : Int64} {lty : CTy}
    {fs : List ExprFrame}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : vcIncDecHeapFinish prog cfg op s mv mh b off lty K) :
    ∃ rv s' mv' mh' m' mods',
      Sem.stepExprPure prog cfg env m mods (.ret (.lval b off lty) (.incDecF op :: fs)) =
        some (.ret (.rval rv lty) fs, m', mods') ∧
      s'.os = s.os ∧
      Refines prog.tags baseEnv cur outer s' env blks m' ∧
      ModsOK cur outer mv' mh' mods' ∧
      K rv lty s' mv' mh' := by
  rcases h with ⟨⟨blk, hbm⟩, hdisj, hbody⟩
  obtain ⟨hb_not, _, hrd_eq⟩ := hr.read_mem (off := off) (ty := lty) hbm
  have hnc := hm.no_conflict_heap hb_not off (sizeofTy prog.tags lty) hdisj
  have hm_cons := hm.cons_heap hb_not off (sizeofTy prog.tags lty)
  cases hrd : Sem.readVal prog.tags s.mem b off lty with
  | none => simp [hrd] at hbody
  | some oldV =>
    simp only [hrd] at hbody
    obtain ⟨newV, newTy, hbin, hts, hk_all⟩ := vcBinary_sound hr hbody
    have hret := vcBindVal_elim hk_all
    cases hw : Sem.writeVal s.mem b off lty newV with
    | none => simp [hw] at hret
    | some m_clean' =>
      simp only [hw] at hret
      obtain ⟨m', _, hwm', _, hr'⟩ := hr.write_mem hw
      cases op with
      | preInc | preDec =>
        refine ⟨newV, { s with mem := m_clean' }, mv, (b, off, sizeofTy prog.tags lty) :: mh,
          m', ⟨b, off, sizeofTy prog.tags lty⟩ :: mods, ?_, rfl, hr', hm_cons, hret⟩
        unfold Sem.stepExprPure
        simp only [hnc, Bool.not_false, guard_true, hrd_eq, hrd, bind, Option.bind, pure, Pure.pure]
        erw [hbin]; dsimp only; rw [hwm']
      | postInc | postDec =>
        refine ⟨oldV, { s with mem := m_clean' }, mv, (b, off, sizeofTy prog.tags lty) :: mh,
          m', ⟨b, off, sizeofTy prog.tags lty⟩ :: mods, ?_, rfl, hr', hm_cons, hret⟩
        unfold Sem.stepExprPure
        simp only [hnc, Bool.not_false, guard_true, hrd_eq, hrd, bind, Option.bind, pure, Pure.pure]
        erw [hbin]; dsimp only; rw [hwm']

private theorem stepExprPure_incDec_lval (prog : Prog) (cfg : PointerConfig) (env : Env)
    (m m' : Mem) (mods : ModSet) (x : String) (b : BlockId) (lty : CTy)
    (oldV newV : Val) (op : IncDecOp) (d : Int) (fs : List ExprFrame)
    (hd : d = match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1)
    (henv : env.lookup x = some (b, lty))
    (hnc : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hrd : Sem.readVal prog.tags m b 0 lty = some oldV)
    (hbin : ∃ t, Sem.applyBinary cfg prog.tags m .add oldV lty
      (.int .i32 (BitVec.ofInt 32 d)) (.int .i32) = some (newV, t))
    (hwm : Sem.writeVal m b 0 lty newV = some m') :
    Sem.stepExprPure prog cfg env m mods (.eval .rval (.incDec op (.var x)) fs) =
      some (.eval .lval (.var x) (.incDecF op :: fs), m, mods) ∧
    Sem.stepExprPure prog cfg env m mods (.eval .lval (.var x) (.incDecF op :: fs)) =
      some (.ret (.lval b 0 lty) (.incDecF op :: fs), m, mods) ∧
    Sem.stepExprPure prog cfg env m mods (.ret (.lval b 0 lty) (.incDecF op :: fs)) =
      some (.ret (.rval (match op with | .preInc | .preDec => newV | _ => oldV) lty) fs,
        m', ⟨b, 0, sizeofTy prog.tags lty⟩ :: mods) := by
  rcases hbin with ⟨t, hbin⟩
  refine ⟨rfl, ?_, ?_⟩
  · unfold Sem.stepExprPure; simp [henv]
  · unfold Sem.stepExprPure
    dsimp only [bind, Option.bind, guard, Pure.pure]
    simp only [hnc, Bool.not_false, ↓reduceIte]
    rw [hrd]; dsimp only
    cases op <;> simp only at hd hbin ⊢ <;> (subst hd; rw [hbin]; dsimp only; rw [hwm])

private theorem vcExpr_sound_aux {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig)
    (specs : SpecEnv prog cfg ext) (baseEnv : Env)
    (Q : Val → Mem → OSState → Prop) (cur : FrameScope) (outer : List FrameScope)
    (env : Env) (blks : List BlockId) (ctx : ExprCtx) (k : Cont) :
    (x : CExpr ⊕ List CExpr) →
      match x with
      | .inl e =>
        ∀ s mv mh m mods fs K,
          Refines prog.tags baseEnv cur outer s env blks m →
          ModsOK cur outer mv mh mods →
          vcExprR prog cfg specs baseEnv s mv mh e K →
          (∀ v ty s' mv' mh' m' mods',
            Refines prog.tags baseEnv cur outer s' env blks m' →
            ModsOK cur outer mv' mh' mods' →
            K v ty s' mv' mh' →
            WPTerm prog cfg ext Q (.running (.expr (.ret (.rval v ty) fs) ctx mods') env blks m' s'.os k)) →
          WPTerm prog cfg ext Q (.running (.expr (.eval .rval e fs) ctx mods) env blks m s.os k)
      | .inr args =>
        ∀ arg0 rest, args = arg0 :: rest →
        ∀ sym fnTy done s mv mh m mods fs K,
          Refines prog.tags baseEnv cur outer s env blks m →
          ModsOK cur outer mv mh mods →
          vcCallArgs prog cfg specs baseEnv s mv mh (arg0 :: rest) done K →
          (∀ sCall sArgs argVals mArgs,
            Refines prog.tags baseEnv cur outer sArgs env blks mArgs →
            Sem.stepDet prog cfg sCall = some (.callFn sym fnTy argVals fs ctx env blks mArgs sArgs.os k) →
            K sArgs argVals →
            WPTerm prog cfg ext Q sCall) →
          WPTerm prog cfg ext Q
            (.running (.expr (.eval .rval arg0 (.callArgF sym fnTy done rest :: fs)) ctx mods) env blks m s.os k)
  | .inl e => by
    intro s mv mh m mods fs K hr hm hvc hcont
    cases e with
    | paren e1 =>
      unfold vcExprR at hvc
      exact WPTerm.of_exprPure rfl
        (vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl e1)
          s mv mh m mods fs K hr hm hvc hcont)
    | lit val lk suf rad sym? =>
      unfold vcExprR at hvc
      exact WPTerm.of_exprPure rfl (hcont _ _ s mv mh m mods hr hm hvc)
    | sizeOfTy ty =>
      unfold vcExprR at hvc
      exact WPTerm.of_exprPure rfl (hcont _ _ s mv mh m mods hr hm hvc)
    | var x =>
      unfold vcExprR at hvc
      cases hl : s.regs.lookup x with
      | some p =>
        rcases p with ⟨v, ty⟩
        simp only [hl] at hvc
        rcases hvc with ⟨hscal, hnot_mv, hne_undef, hk⟩
        obtain ⟨sl, hsl, hname, hty, henv, hrd⟩ := hr.lookup_reg hl
        have hnc : mods.conflicts sl.blk 0 (sizeofTy prog.tags ty) = false :=
          hm.no_conflict_var hr.nodup_blks hsl (hname ▸ hnot_mv) 0 (sizeofTy prog.tags ty)
        have hrd_place : Sem.readPlace prog.tags m mods .rval sl.blk 0 ty = some (.rval v ty.decay) := by
          unfold Sem.readPlace
          unfold isScalarPlaceTy at hscal
          cases hu : ty.unqual <;> simp [hu] at hscal
          all_goals simp only [hnc, Bool.not_false, guard_true, hrd hne_undef,
            bind, Option.bind, Option.map_some]
        have hstep : Sem.stepExprPure prog cfg env m mods (.eval .rval (.var x) fs) =
            some (.ret (.rval v ty.decay) fs, m, mods) := by
          unfold Sem.stepExprPure
          simp only [henv, hrd_place, Option.map_some]
        exact WPTerm.of_exprPure hstep (hcont v ty.decay s mv mh m mods hr hm hk)
      | none =>
        simp only [hl] at hvc
        have henv : env.lookup x = baseEnv.lookup x := hr.lookup_none hl
        cases hbase : baseEnv.lookup x with
        | some bp =>
          rcases bp with ⟨b, ty⟩
          simp only [hbase] at hvc
          obtain ⟨rv, hrd_place, hkr⟩ := vcReadHeapPlace_sound hr hm hvc
          have hstep : Sem.stepExprPure prog cfg env m mods (.eval .rval (.var x) fs) =
              some (.ret (.rval rv ty.decay) fs, m, mods) := by
            unfold Sem.stepExprPure
            simp only [henv, hbase, hrd_place, Option.map_some]
          exact WPTerm.of_exprPure hstep (hcont rv ty.decay s mv mh m mods hr hm hkr)
        | none =>
          simp only [hbase] at hvc
          cases hec : Sem.enumConst? prog.tags x with
          | some ev =>
            simp only [hec] at hvc
            have hstep : Sem.stepExprPure prog cfg env m mods (.eval .rval (.var x) fs) =
                some (.ret (.rval (Sem.ofIntCast .i32 ev) (.int .i32)) fs, m, mods) := by
              unfold Sem.stepExprPure
              simp [henv, hbase, hec]
            exact WPTerm.of_exprPure hstep (hcont _ _ s mv mh m mods hr hm hvc.2)
          | none =>
            simp only [hec] at hvc
            cases hfp : prog.fnProtos x with
            | none => simp [hfp] at hvc
            | some p =>
              rcases p with ⟨r, ps, va⟩
              simp only [hfp] at hvc
              have hstep : Sem.stepExprPure prog cfg env m mods (.eval .rval (.var x) fs) =
                  some (.ret (.rval (.fnPtr x) (.fnPtr r ps va)) fs, m, mods) := by
                unfold Sem.stepExprPure
                simp [henv, hbase, hec, hfp]
              exact WPTerm.of_exprPure hstep (hcont _ _ s mv mh m mods hr hm hvc.2)
    | unary op e1 =>
      unfold vcExprR at hvc
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl e1)
        s mv mh m mods (.unaryF op :: fs) _ hr hm hvc ?_
      intro v1 t1 s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
      obtain ⟨rv, rt, hev, hkr⟩ := vcUnary_sound hk1
      have hstep : Sem.stepExprPure prog cfg env m1 mods1 (.ret (.rval v1 t1) (.unaryF op :: fs)) =
          some (.ret (.rval rv rt) fs, m1, mods1) := by
        unfold Sem.stepExprPure
        simp [hev]
      exact WPTerm.of_exprPure hstep (hcont rv rt s1 mv1 mh1 m1 mods1 hr1 hm1 hkr)
    | cast target e1 =>
      unfold vcExprR at hvc
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl e1)
        s mv mh m mods (.castF target :: fs) _ hr hm hvc ?_
      intro v1 t1 s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
      obtain ⟨cv, hcast, hkr⟩ := vcCast_sound hr1 hk1
      have hstep : Sem.stepExprPure prog cfg env m1 mods1 (.ret (.rval v1 t1) (.castF target :: fs)) =
          some (.ret (.rval cv target) fs, m1, mods1) := by
        unfold Sem.stepExprPure
        simp [hcast]
      exact WPTerm.of_exprPure hstep (hcont cv target s1 mv1 mh1 m1 mods1 hr1 hm1 hkr)
    | binary op l r =>
      unfold vcExprR at hvc
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl l)
        s mv mh m mods (.binLhsF op r :: fs) _ hr hm hvc ?_
      intro v1 t1 s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl r)
        s1 mv1 mh1 m1 mods1 (.binRhsF op v1 t1 :: fs) _ hr1 hm1 hk1 ?_
      intro v2 t2 s2 mv2 mh2 m2 mods2 hr2 hm2 hk2
      obtain ⟨rv, rt, hbin, hkr⟩ := vcBinary_sound hr2 hk2
      have hstep : Sem.stepExprPure prog cfg env m2 mods2 (.ret (.rval v2 t2) (.binRhsF op v1 t1 :: fs)) =
          some (.ret (.rval rv rt) fs, m2, mods2) := by
        unfold Sem.stepExprPure
        simp [hbin]
      exact WPTerm.of_exprPure hstep (hcont rv rt s2 mv2 mh2 m2 mods2 hr2 hm2 hkr)
    | logAnd l r =>
      unfold vcExprR at hvc
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl l)
        s mv mh m mods (.logAndF r :: fs) _ hr hm hvc ?_
      intro v1 t1 s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
      obtain ⟨b1, htr1, hbt, hbf⟩ := vcBranch_elim hk1
      cases b1
      · have hstep : Sem.stepExprPure prog cfg env m1 mods1 (.ret (.rval v1 t1) (.logAndF r :: fs)) =
            some (.ret (.rval (.int .i32 0) (.int .i32)) fs, m1, mods1) := by
          unfold Sem.stepExprPure
          simp [htr1, bind, Option.bind, pure, Pure.pure]
        exact WPTerm.of_exprPure hstep (hcont _ _ s1 mv1 mh1 m1 mods1 hr1 hm1 (hbf rfl))
      · have hstep : Sem.stepExprPure prog cfg env m1 mods1 (.ret (.rval v1 t1) (.logAndF r :: fs)) =
            some (.eval .rval r (.logAndEndF :: fs), m1, []) := by
          unfold Sem.stepExprPure
          simp [htr1, bind, Option.bind, pure, Pure.pure]
        refine WPTerm.of_exprPure hstep ?_
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl r)
          s1 [] [] m1 [] (.logAndEndF :: fs) _ hr1 (ModsOK.nil cur outer [] []) (hbt rfl) ?_
        intro v2 t2 s2 mv2 mh2 m2 mods2 hr2 hm2 hk2
        obtain ⟨b2, htr2, hbt2, hbf2⟩ := vcBranch_elim hk2
        cases b2
        · have hstep2 : Sem.stepExprPure prog cfg env m2 mods2 (.ret (.rval v2 t2) (.logAndEndF :: fs)) =
              some (.ret (.rval (.int .i32 0) (.int .i32)) fs, m2, mods2) := by
            unfold Sem.stepExprPure
            simp [htr2, bind, Option.bind, pure, Pure.pure]
          exact WPTerm.of_exprPure hstep2 (hcont _ _ s2 mv2 mh2 m2 mods2 hr2 hm2 (hbf2 rfl))
        · have hstep2 : Sem.stepExprPure prog cfg env m2 mods2 (.ret (.rval v2 t2) (.logAndEndF :: fs)) =
              some (.ret (.rval (.int .i32 1) (.int .i32)) fs, m2, mods2) := by
            unfold Sem.stepExprPure
            simp [htr2, bind, Option.bind, pure, Pure.pure]
          exact WPTerm.of_exprPure hstep2 (hcont _ _ s2 mv2 mh2 m2 mods2 hr2 hm2 (hbt2 rfl))
    | logOr l r =>
      unfold vcExprR at hvc
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl l)
        s mv mh m mods (.logOrF r :: fs) _ hr hm hvc ?_
      intro v1 t1 s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
      obtain ⟨b1, htr1, hbt, hbf⟩ := vcBranch_elim hk1
      cases b1
      · have hstep : Sem.stepExprPure prog cfg env m1 mods1 (.ret (.rval v1 t1) (.logOrF r :: fs)) =
            some (.eval .rval r (.logOrEndF :: fs), m1, []) := by
          unfold Sem.stepExprPure
          simp [htr1, bind, Option.bind, pure, Pure.pure]
        refine WPTerm.of_exprPure hstep ?_
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl r)
          s1 [] [] m1 [] (.logOrEndF :: fs) _ hr1 (ModsOK.nil cur outer [] []) (hbf rfl) ?_
        intro v2 t2 s2 mv2 mh2 m2 mods2 hr2 hm2 hk2
        obtain ⟨b2, htr2, hbt2, hbf2⟩ := vcBranch_elim hk2
        cases b2
        · have hstep2 : Sem.stepExprPure prog cfg env m2 mods2 (.ret (.rval v2 t2) (.logOrEndF :: fs)) =
              some (.ret (.rval (.int .i32 0) (.int .i32)) fs, m2, mods2) := by
            unfold Sem.stepExprPure
            simp [htr2, bind, Option.bind, pure, Pure.pure]
          exact WPTerm.of_exprPure hstep2 (hcont _ _ s2 mv2 mh2 m2 mods2 hr2 hm2 (hbf2 rfl))
        · have hstep2 : Sem.stepExprPure prog cfg env m2 mods2 (.ret (.rval v2 t2) (.logOrEndF :: fs)) =
              some (.ret (.rval (.int .i32 1) (.int .i32)) fs, m2, mods2) := by
            unfold Sem.stepExprPure
            simp [htr2, bind, Option.bind, pure, Pure.pure]
          exact WPTerm.of_exprPure hstep2 (hcont _ _ s2 mv2 mh2 m2 mods2 hr2 hm2 (hbt2 rfl))
      · have hstep : Sem.stepExprPure prog cfg env m1 mods1 (.ret (.rval v1 t1) (.logOrF r :: fs)) =
            some (.ret (.rval (.int .i32 1) (.int .i32)) fs, m1, mods1) := by
          unfold Sem.stepExprPure
          simp [htr1, bind, Option.bind, pure, Pure.pure]
        exact WPTerm.of_exprPure hstep (hcont _ _ s1 mv1 mh1 m1 mods1 hr1 hm1 (hbt rfl))
    | cond c t f =>
      unfold vcExprR at hvc
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl c)
        s mv mh m mods (.condF t f :: fs) _ hr hm hvc ?_
      intro vc tc s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
      obtain ⟨b, htr, hbt, hbf⟩ := vcBranch_elim hk1
      cases b
      · have hstep : Sem.stepExprPure prog cfg env m1 mods1 (.ret (.rval vc tc) (.condF t f :: fs)) =
            some (.eval .rval f fs, m1, []) := by
          unfold Sem.stepExprPure
          simp [htr, bind, Option.bind, pure, Pure.pure]
        exact WPTerm.of_exprPure hstep
          (vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl f)
            s1 [] [] m1 [] fs K hr1 (ModsOK.nil cur outer [] []) (hbf rfl) hcont)
      · have hstep : Sem.stepExprPure prog cfg env m1 mods1 (.ret (.rval vc tc) (.condF t f :: fs)) =
            some (.eval .rval t fs, m1, []) := by
          unfold Sem.stepExprPure
          simp [htr, bind, Option.bind, pure, Pure.pure]
        exact WPTerm.of_exprPure hstep
          (vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl t)
            s1 [] [] m1 [] fs K hr1 (ModsOK.nil cur outer [] []) (hbt rfl) hcont)
    | comma l r =>
      unfold vcExprR at hvc
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl l)
        s mv mh m mods (.commaF r :: fs) _ hr hm hvc ?_
      intro v1 t1 s1 mv1 mh1 m1 mods1 hr1 _ hk1
      exact WPTerm.of_exprPure rfl
        (vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl r)
          s1 [] [] m1 [] fs K hr1 (ModsOK.nil cur outer [] []) hk1 hcont)
    | deref e1 =>
      unfold vcExprR at hvc
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl e1)
        s mv mh m mods (.derefF .rval :: fs) _ hr hm hvc ?_
      intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
      cases hu : pty.unqual <;> simp only [hu] at hk1
      all_goals try cases hk1
      cases p <;> simp only at hk1
      all_goals try cases hk1
      next el b off =>
        obtain ⟨rv, hrd_place, hkr⟩ := vcReadHeapPlace_sound hr1 hm1 hk1
        have hstep : Sem.stepExprPure prog cfg env m1 mods1 (.ret (.rval (.ptr b off) pty) (.derefF .rval :: fs)) =
            some (.ret (.rval rv el.decay) fs, m1, mods1) := by
          unfold Sem.stepExprPure
          simp [hu, hrd_place, bind, Option.bind, pure, Pure.pure]
        exact WPTerm.of_exprPure hstep (hcont rv el.decay s1 mv1 mh1 m1 mods1 hr1 hm1 hkr)
    | index base idx =>
      unfold vcExprR at hvc
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl base)
        s mv mh m mods (.indexBaseF .rval idx :: fs) _ hr hm hvc ?_
      intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl idx)
        s1 mv1 mh1 m1 mods1 (.indexIdxF .rval p pty :: fs) _ hr1 hm1 hk1 ?_
      intro iv it s2 mv2 mh2 m2 mods2 hr2 hm2 hk2
      cases hu : pty.unqual <;> cases hvi : Sem.valAsInt? iv <;> simp only [hu, hvi] at hk2
      all_goals try cases hk2
      next el pi =>
        cases hadd : Sem.evalPtrAdd cfg prog.tags s2.mem p el pi.2 with
        | none => simp [hadd] at hk2
        | some pv =>
          cases pv <;> simp only [hadd] at hk2
          all_goals try cases hk2
          next b off =>
            obtain ⟨rv, hrd_place, hkr⟩ := vcReadHeapPlace_sound hr2 hm2 hk2
            have hadd_m := hr2.evalPtrAdd_mem hadd
            have hstep : Sem.stepExprPure prog cfg env m2 mods2 (.ret (.rval iv it) (.indexIdxF .rval p pty :: fs)) =
                some (.ret (.rval rv el.decay) fs, m2, mods2) := by
              unfold Sem.stepExprPure
              simp [hu, hvi, hadd_m, hrd_place, bind, Option.bind, pure, Pure.pure]
            exact WPTerm.of_exprPure hstep (hcont rv el.decay s2 mv2 mh2 m2 mods2 hr2 hm2 hkr)
    | arrow base fld =>
      unfold vcExprR at hvc
      refine WPTerm.of_exprPure rfl ?_
      refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl base)
        s mv mh m mods (.arrowF .rval fld :: fs) _ hr hm hvc ?_
      intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
      cases hu : pty.unqual <;> simp only [hu] at hk1
      all_goals try cases hk1
      cases p <;> simp only at hk1
      all_goals try cases hk1
      next sty b off =>
        cases hfl : fieldLayout? prog.tags sty fld with
        | none => simp [hfl] at hk1
        | some fp =>
          simp only [hfl] at hk1
          obtain ⟨rv, hrd_place, hkr⟩ := vcReadHeapPlace_sound hr1 hm1 hk1
          have hstep : Sem.stepExprPure prog cfg env m1 mods1 (.ret (.rval (.ptr b off) pty) (.arrowF .rval fld :: fs)) =
              some (.ret (.rval rv fp.2.decay) fs, m1, mods1) := by
            unfold Sem.stepExprPure
            simp only [hu, hfl, hrd_place, bind, Option.bind, pure, Pure.pure]
          exact WPTerm.of_exprPure hstep (hcont rv fp.2.decay s1 mv1 mh1 m1 mods1 hr1 hm1 hkr)
    | incDec op lhs =>
      cases lhs with
      | var x =>
        unfold vcExprR at hvc
        cases hl : s.regs.lookup x with
        | none => simp [hl] at hvc
        | some pr =>
          rcases pr with ⟨oldV, lty⟩
          simp only [hl] at hvc
          rcases hvc with ⟨hnot_mv, hne_undef, hnc_ty, hbinVC⟩
          obtain ⟨sl, hsl, hname, hty, henv, hrd⟩ := hr.lookup_reg hl
          have hnc_mod : mods.conflicts sl.blk 0 (sizeofTy prog.tags lty) = false :=
            hm.no_conflict_var hr.nodup_blks hsl (hname ▸ hnot_mv) 0 (sizeofTy prog.tags lty)
          obtain ⟨newV, newTy, hbin, hts, hk_all⟩ := vcBinary_sound hr hbinVC
          obtain ⟨sl2, hsl2, m', hn2, ht2, henv2, hwm, _, hr'⟩ := hr.write_reg hl hnc_ty hts
          have hblk_eq : sl2.blk = sl.blk := by
            rw [henv, Option.some.injEq, Prod.mk.injEq] at henv2
            exact henv2.1.symm
          rw [hblk_eq] at hwm
          have hret := vcBindVal_elim hk_all
          obtain ⟨hs1, hs2, hs3⟩ := stepExprPure_incDec_lval prog cfg env m m' mods x sl.blk lty
            oldV newV op _ fs (by cases op <;> rfl) henv hnc_mod (hrd hne_undef) ⟨newTy, hbin⟩ hwm
          cases op <;> exact WPTerm.of_exprPure hs1 (WPTerm.of_exprPure hs2 (WPTerm.of_exprPure hs3
            (hcont _ lty
              { s with regs := s.regs.set x newV lty } (x :: mv) mh m'
              (⟨sl.blk, 0, sizeofTy prog.tags lty⟩ :: mods) hr'
              (hname ▸ hm.cons_var hsl 0 (sizeofTy prog.tags lty)) hret)))
      | deref base =>
        unfold vcExprR at hvc
        refine WPTerm.of_exprPure rfl (WPTerm.of_exprPure rfl ?_)
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl base)
          s mv mh m mods (.derefF .lval :: .incDecF op :: fs) _ hr hm hvc ?_
        intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
        cases hu : pty.unqual with
        | ptr el =>
          simp only [hu] at hk1
          cases p with
          | ptr b off =>
            rcases hk1 with ⟨_, _, hinc⟩
            have hstep_deref : Sem.stepExprPure prog cfg env m1 mods1
                (.ret (.rval (.ptr b off) pty) (.derefF .lval :: .incDecF op :: fs)) =
                some (.ret (.lval b off el) (.incDecF op :: fs), m1, mods1) := by
              unfold Sem.stepExprPure
              simp only [hu, Sem.readPlace, bind, Option.bind, pure, Pure.pure]
            obtain ⟨rv, s2, mv2, mh2, m2, mods2, hstep_inc, hs_os, hr2, hm2, hk2⟩ :=
              vcIncDecHeapFinish_sound hr1 hm1 hinc
            rw [← hs_os]
            exact WPTerm.of_exprPure hstep_deref (WPTerm.of_exprPure hstep_inc
              (hcont rv el s2 mv2 mh2 m2 mods2 hr2 hm2 hk2))
          | _ => simp only at hk1
        | _ => simp only [hu] at hk1
      | index base idx =>
        unfold vcExprR at hvc
        refine WPTerm.of_exprPure rfl (WPTerm.of_exprPure rfl ?_)
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl base)
          s mv mh m mods (.indexBaseF .lval idx :: .incDecF op :: fs) _ hr hm hvc ?_
        intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
        refine WPTerm.of_exprPure rfl ?_
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl idx)
          s1 mv1 mh1 m1 mods1 (.indexIdxF .lval p pty :: .incDecF op :: fs) _ hr1 hm1 hk1 ?_
        intro iv it s2 mv2 mh2 m2 mods2 hr2 hm2 hk2
        cases hu : pty.unqual with
        | ptr el =>
          cases hvi : Sem.valAsInt? iv with
          | none => simp [hu, hvi] at hk2
          | some pi =>
            simp only [hu, hvi] at hk2
            cases hadd : Sem.evalPtrAdd cfg prog.tags s2.mem p el pi.2 with
            | none => simp [hadd] at hk2
            | some pv =>
              simp only [hadd] at hk2
              cases pv with
              | ptr b off =>
                rcases hk2 with ⟨_, _, hinc⟩
                have hadd_m := hr2.evalPtrAdd_mem hadd
                have hstep_idx : Sem.stepExprPure prog cfg env m2 mods2
                    (.ret (.rval iv it) (.indexIdxF .lval p pty :: .incDecF op :: fs)) =
                    some (.ret (.lval b off el) (.incDecF op :: fs), m2, mods2) := by
                  unfold Sem.stepExprPure
                  simp only [hu, hvi, hadd_m, Sem.readPlace, bind, Option.bind, pure, Pure.pure]
                obtain ⟨rv, s3, mv3, mh3, m3, mods3, hstep_inc, hs_os, hr3, hm3, hk3⟩ :=
                  vcIncDecHeapFinish_sound hr2 hm2 hinc
                rw [← hs_os]
                exact WPTerm.of_exprPure hstep_idx (WPTerm.of_exprPure hstep_inc
                  (hcont rv el s3 mv3 mh3 m3 mods3 hr3 hm3 hk3))
              | _ => cases hk2
        | _ => simp [hu] at hk2
      | arrow base fld =>
        unfold vcExprR at hvc
        refine WPTerm.of_exprPure rfl (WPTerm.of_exprPure rfl ?_)
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl base)
          s mv mh m mods (.arrowF .lval fld :: .incDecF op :: fs) _ hr hm hvc ?_
        intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
        cases hu : pty.unqual <;> simp only [hu] at hk1
        all_goals try cases hk1
        cases p <;> simp only at hk1
        all_goals try cases hk1
        next sty b off =>
          cases hfl : fieldLayout? prog.tags sty fld with
          | none => simp [hfl] at hk1
          | some fp =>
            simp only [hfl] at hk1
            rcases hk1 with ⟨_, _, hinc⟩
            have hstep_arrow : Sem.stepExprPure prog cfg env m1 mods1
                (.ret (.rval (.ptr b off) pty) (.arrowF .lval fld :: .incDecF op :: fs)) =
                some (.ret (.lval b (Int64.ofInt (off.toInt + fp.1)) fp.2) (.incDecF op :: fs), m1, mods1) := by
              unfold Sem.stepExprPure
              simp only [hu, hfl, Sem.readPlace, bind, Option.bind, pure, Pure.pure]
            obtain ⟨rv, s2, mv2, mh2, m2, mods2, hstep_inc, hs_os, hr2, hm2, hk2⟩ :=
              vcIncDecHeapFinish_sound hr1 hm1 hinc
            rw [← hs_os]
            exact WPTerm.of_exprPure hstep_arrow (WPTerm.of_exprPure hstep_inc
              (hcont rv fp.2 s2 mv2 mh2 m2 mods2 hr2 hm2 hk2))
      | _ => unfold vcExprR at hvc; cases hvc
    | assign op lhs rhs =>
      cases lhs with
      | var x =>
        unfold vcExprR at hvc
        cases hl0 : s.regs.lookup x with
        | none => simp [hl0] at hvc
        | some pr0 =>
          rcases pr0 with ⟨_, lty⟩
          simp only [hl0] at hvc
          obtain ⟨sl0, hsl0, hname0, hty0, henv0, _⟩ := hr.lookup_reg hl0
          have hstep1 : Sem.stepExprPure prog cfg env m mods (.eval .rval (.assign op (.var x) rhs) fs) =
              some (.eval .lval (.var x) (.assignLhsF op rhs :: fs), m, mods) := rfl
          have hstep2 : Sem.stepExprPure prog cfg env m mods (.eval .lval (.var x) (.assignLhsF op rhs :: fs)) =
              some (.ret (.lval sl0.blk 0 lty) (.assignLhsF op rhs :: fs), m, mods) := by
            unfold Sem.stepExprPure; simp [henv0]
          refine WPTerm.of_exprPure hstep1 (WPTerm.of_exprPure hstep2 (WPTerm.of_exprPure rfl ?_))
          refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl rhs)
            s mv mh m mods (.assignRhsF op sl0.blk 0 lty :: fs) _ hr hm hvc ?_
          intro rval rty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
          rcases hk1 with ⟨hnot_mv1, hnc_ty, hbody⟩
          have hnc_mod : mods1.conflicts sl0.blk 0 (sizeofTy prog.tags lty) = false :=
            hm1.no_conflict_var hr1.nodup_blks hsl0 (hname0 ▸ hnot_mv1) 0 (sizeofTy prog.tags lty)
          cases hl1 : s1.regs.lookup x with
          | none => simp [hl1] at hbody
          | some pr1 =>
            rcases pr1 with ⟨oldV, lty1⟩
            simp only [hl1] at hbody
            rcases hbody with ⟨hlty_eq, hrest⟩
            subst hlty_eq
            obtain ⟨sl1, hsl1, hname1, hty1, henv1, hrd1⟩ := hr1.lookup_reg hl1
            have hblk1 : sl1.blk = sl0.blk := by
              rw [henv0, Option.some.injEq, Prod.mk.injEq] at henv1
              exact henv1.1.symm
            rw [hblk1] at hrd1
            cases hop : Sem.assignOpToBin? op with
            | none =>
              simp only [hop] at hrest
              obtain ⟨cv, hcast, ht, hk_all⟩ := vcCast_sound hr1 hrest
              obtain ⟨sl2, hsl2, m2, hn2, ht2, henv2, hwm, _, hr2⟩ := hr1.write_reg hl1 hnc_ty ht
              have hblk2 : sl2.blk = sl0.blk := by
                rw [henv0, Option.some.injEq, Prod.mk.injEq] at henv2
                exact henv2.1.symm
              rw [hblk2] at hwm
              have hwp : Sem.writePlace prog.tags m1 sl0.blk 0 lty1 (.rval rval rty) =
                  some (.rval cv lty1, m2) := writePlace_rval_cast ht hcast hwm
              have hstep : Sem.stepExprPure prog cfg env m1 mods1
                  (.ret (.rval rval rty) (.assignRhsF op sl0.blk 0 lty1 :: fs)) =
                  some (.ret (.rval cv lty1) fs, m2, ⟨sl0.blk, 0, sizeofTy prog.tags lty1⟩ :: mods1) := by
                unfold Sem.stepExprPure
                dsimp only [bind, Option.bind, guard, Pure.pure]
                simp only [hnc_mod, Bool.not_false, ↓reduceIte, hop]
                rw [hwp]
              exact WPTerm.of_exprPure hstep
                (hcont cv lty1 { s1 with regs := s1.regs.set x cv lty1 } (x :: mv1) mh1 m2
                  (⟨sl0.blk, 0, sizeofTy prog.tags lty1⟩ :: mods1) hr2
                  (hname0 ▸ hm1.cons_var hsl0 0 (sizeofTy prog.tags lty1)) (vcBindVal_elim hk_all))
            | some bop =>
              simp only [hop] at hrest
              rcases hrest with ⟨hne_undef, hbinVC⟩
              obtain ⟨rawV, rawTy, hbin, hcastVC⟩ := vcBinary_sound hr1 hbinVC
              obtain ⟨cv, hcast, ht, hk_all⟩ := vcCast_sound hr1 hcastVC
              obtain ⟨sl2, hsl2, m2, hn2, ht2, henv2, hwm, _, hr2⟩ := hr1.write_reg hl1 hnc_ty ht
              have hblk2 : sl2.blk = sl0.blk := by
                rw [henv0, Option.some.injEq, Prod.mk.injEq] at henv2
                exact henv2.1.symm
              rw [hblk2] at hwm
              have hwp : Sem.writePlace prog.tags m1 sl0.blk 0 lty1 (.rval rawV lty1) =
                  some (.rval cv lty1, m2) := writePlace_rval_cast ht hcast hwm
              have hstep : Sem.stepExprPure prog cfg env m1 mods1
                  (.ret (.rval rval rty) (.assignRhsF op sl0.blk 0 lty1 :: fs)) =
                  some (.ret (.rval cv lty1) fs, m2, ⟨sl0.blk, 0, sizeofTy prog.tags lty1⟩ :: mods1) := by
                unfold Sem.stepExprPure
                dsimp only [bind, Option.bind, guard, Pure.pure]
                simp only [hnc_mod, Bool.not_false, ↓reduceIte, hop]
                rw [hrd1 hne_undef]; dsimp only
                rw [hbin]; dsimp only
                rw [hwp]
              exact WPTerm.of_exprPure hstep
                (hcont cv lty1 { s1 with regs := s1.regs.set x cv lty1 } (x :: mv1) mh1 m2
                  (⟨sl0.blk, 0, sizeofTy prog.tags lty1⟩ :: mods1) hr2
                  (hname0 ▸ hm1.cons_var hsl0 0 (sizeofTy prog.tags lty1)) (vcBindVal_elim hk_all))
      | deref base =>
        unfold vcExprR at hvc
        refine WPTerm.of_exprPure rfl (WPTerm.of_exprPure rfl ?_)
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl base)
          s mv mh m mods (.derefF .lval :: .assignLhsF op rhs :: fs) _ hr hm hvc ?_
        intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
        cases hu : pty.unqual <;> simp only [hu] at hk1
        all_goals try cases hk1
        cases p <;> simp only at hk1
        all_goals try cases hk1
        next el b off =>
          have hstep_deref : Sem.stepExprPure prog cfg env m1 mods1
              (.ret (.rval (.ptr b off) pty) (.derefF .lval :: .assignLhsF op rhs :: fs)) =
              some (.ret (.lval b off el) (.assignLhsF op rhs :: fs), m1, mods1) := by
            unfold Sem.stepExprPure
            simp only [hu, Sem.readPlace, bind, Option.bind, pure, Pure.pure]
          refine WPTerm.of_exprPure hstep_deref (WPTerm.of_exprPure rfl ?_)
          refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl rhs)
            s1 mv1 mh1 m1 mods1 (.assignRhsF op b off el :: fs) _ hr1 hm1 hk1 ?_
          intro rval rty s2 mv2 mh2 m2 mods2 hr2 hm2 hk2
          obtain ⟨rv, rt, s3, mv3, mh3, m3, mods3, hstep_rhs, hs_os, hr3, hm3, hk3⟩ :=
            vcAssignArrowFinish_sound hr2 hm2 hk2
          rw [← hs_os]
          exact WPTerm.of_exprPure hstep_rhs (hcont rv rt s3 mv3 mh3 m3 mods3 hr3 hm3 hk3)
      | arrow base fld =>
        unfold vcExprR at hvc
        refine WPTerm.of_exprPure rfl (WPTerm.of_exprPure rfl ?_)
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl base)
          s mv mh m mods (.arrowF .lval fld :: .assignLhsF op rhs :: fs) _ hr hm hvc ?_
        intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
        cases hu : pty.unqual <;> simp only [hu] at hk1
        all_goals try cases hk1
        cases p <;> simp only at hk1
        all_goals try cases hk1
        next sty b off =>
          cases hfl : fieldLayout? prog.tags sty fld with
          | none => simp [hfl] at hk1
          | some fp =>
            simp only [hfl] at hk1
            have hstep_arrow : Sem.stepExprPure prog cfg env m1 mods1
                (.ret (.rval (.ptr b off) pty) (.arrowF .lval fld :: .assignLhsF op rhs :: fs)) =
                some (.ret (.lval b (Int64.ofInt (off.toInt + fp.1)) fp.2) (.assignLhsF op rhs :: fs), m1, mods1) := by
              unfold Sem.stepExprPure
              simp only [hu, hfl, Sem.readPlace, bind, Option.bind, pure, Pure.pure]
            refine WPTerm.of_exprPure hstep_arrow (WPTerm.of_exprPure rfl ?_)
            refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl rhs)
              s1 mv1 mh1 m1 mods1 (.assignRhsF op b (Int64.ofInt (off.toInt + fp.1)) fp.2 :: fs) _ hr1 hm1 hk1 ?_
            intro rval rty s2 mv2 mh2 m2 mods2 hr2 hm2 hk2
            obtain ⟨rv, rt, s3, mv3, mh3, m3, mods3, hstep_rhs, hs_os, hr3, hm3, hk3⟩ :=
              vcAssignArrowFinish_sound hr2 hm2 hk2
            rw [← hs_os]
            exact WPTerm.of_exprPure hstep_rhs (hcont rv rt s3 mv3 mh3 m3 mods3 hr3 hm3 hk3)
      | index base idx =>
        unfold vcExprR at hvc
        refine WPTerm.of_exprPure rfl (WPTerm.of_exprPure rfl ?_)
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl base)
          s mv mh m mods (.indexBaseF .lval idx :: .assignLhsF op rhs :: fs) _ hr hm hvc ?_
        intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
        refine WPTerm.of_exprPure rfl ?_
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl idx)
          s1 mv1 mh1 m1 mods1 (.indexIdxF .lval p pty :: .assignLhsF op rhs :: fs) _ hr1 hm1 hk1 ?_
        intro iv it s2 mv2 mh2 m2 mods2 hr2 hm2 hk2
        cases hu : pty.unqual <;> cases hvi : Sem.valAsInt? iv <;> simp only [hu, hvi] at hk2
        all_goals try cases hk2
        next el pi =>
          cases hadd : Sem.evalPtrAdd cfg prog.tags s2.mem p el pi.2 with
          | none => simp [hadd] at hk2
          | some pv =>
            cases pv <;> simp only [hadd] at hk2
            all_goals try cases hk2
            next b off =>
              have hadd_m := hr2.evalPtrAdd_mem hadd
              have hstep_idx : Sem.stepExprPure prog cfg env m2 mods2
                  (.ret (.rval iv it) (.indexIdxF .lval p pty :: .assignLhsF op rhs :: fs)) =
                  some (.ret (.lval b off el) (.assignLhsF op rhs :: fs), m2, mods2) := by
                unfold Sem.stepExprPure
                simp only [hu, hvi, hadd_m, Sem.readPlace, bind, Option.bind, pure, Pure.pure]
              refine WPTerm.of_exprPure hstep_idx (WPTerm.of_exprPure rfl ?_)
              refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl rhs)
                s2 mv2 mh2 m2 mods2 (.assignRhsF op b off el :: fs) _ hr2 hm2 hk2 ?_
              intro rval rty s3 mv3 mh3 m3 mods3 hr3 hm3 hk3
              obtain ⟨rv, rt, s4, mv4, mh4, m4, mods4, hstep_rhs, hs_os, hr4, hm4, hk4⟩ :=
                vcAssignArrowFinish_sound hr3 hm3 hk3
              rw [← hs_os]
              exact WPTerm.of_exprPure hstep_rhs (hcont rv rt s4 mv4 mh4 m4 mods4 hr4 hm4 hk4)
      | _ => unfold vcExprR at hvc; cases hvc
    | call fn args =>
      let hcall_spec : ∀ (sym : String) (fnTy : CTy) (spec : CallSpec prog cfg ext),
          specs sym = some spec → spec.sym = sym →
          fnTy.unqual = .fnPtr spec.retTy spec.paramTys false →
          ∀ s1 mv1 mh1 m1 mods1,
          Refines prog.tags baseEnv cur outer s1 env blks m1 →
          ModsOK cur outer mv1 mh1 mods1 →
          vcCallArgs prog cfg specs baseEnv s1 mv1 mh1 args [] (fun sArgs argVals =>
            match Sem.coerceCallArgs sArgs.mem spec.paramTys false argVals with
            | some coerced =>
              spec.pre sArgs.mem sArgs.os coerced ∧
              ∀ rv m' os', spec.post sArgs.mem sArgs.os coerced rv m' os' →
                K rv spec.retTy { sArgs with mem := m', os := os' } [] []
            | none => False) →
          WPTerm prog cfg ext Q
            (.running (.expr (.ret (.rval (.fnPtr sym) fnTy)
              (.callFnF args :: fs)) ctx mods1) env blks m1 s1.os k) := by
        intro sym fnTy spec _ hsym_eq hsig_eq s1 mv1 mh1 m1 mods1 hr1 hm1 hargs_vc
        let hcall_fn : ∀ sCall sArgs argVals mArgs,
            Refines prog.tags baseEnv cur outer sArgs env blks mArgs →
            Sem.stepDet prog cfg sCall = some (.callFn sym fnTy
              argVals fs ctx env blks mArgs sArgs.os k) →
            (match Sem.coerceCallArgs sArgs.mem spec.paramTys false argVals with
              | some coerced =>
                spec.pre sArgs.mem sArgs.os coerced ∧
                ∀ rv m' os', spec.post sArgs.mem sArgs.os coerced rv m' os' →
                  K rv spec.retTy { sArgs with mem := m', os := os' } [] []
              | none => False) →
            WPTerm prog cfg ext Q sCall := by
          intro sCall sArgs argVals mArgs hrA hdet hpost_vc
          cases hco : Sem.coerceCallArgs sArgs.mem spec.paramTys false argVals with
          | none => simp [hco] at hpost_vc
          | some coerced =>
            simp only [hco] at hpost_vc
            have hco_m := hrA.coerceCallArgs_mem hco
            have hpre_m : spec.pre mArgs sArgs.os coerced :=
              spec.pre_mono (allSlotBlks cur outer) hrA.nextBlock_le
                (fun b hb => (hrA.slots_absent b hb).1) hrA.blocks_agree hpost_vc.1
            have hdet' : Sem.stepDet prog cfg sCall = some (.callFn spec.sym fnTy
                argVals fs ctx env blks mArgs sArgs.os k) := by
              rw [hsym_eq]; exact hdet
            refine spec.sound hdet' hsig_eq hco_m hpre_m (fun rv m_after os' hsp_post => ?_)
            obtain ⟨hnext, hstack⟩ := spec.post_stack hsp_post
            have hr_after := hrA.after_call (os' := os') hnext hstack
            have hdrop_post := spec.post_drop (allSlotBlks cur outer) hrA.nextBlock_le
              (fun b hb => (hrA.slots_absent b hb).1)
              (fun b hb => (hrA.slots_absent b hb).2) hrA.blocks_agree hsp_post
            exact hcont rv spec.retTy
              { sArgs with mem := dropBlks m_after (allSlotBlks cur outer), os := os' }
              [] [] m_after [] hr_after (ModsOK.nil cur outer [] [])
              (hpost_vc.2 rv _ os' hdrop_post)
        cases args with
        | nil =>
          unfold vcCallArgs at hargs_vc
          exact hcall_fn _ s1 [] m1 hr1 (by rfl) hargs_vc
        | cons arg0 rest =>
          refine WPTerm.of_exprPure rfl ?_
          exact vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k
            (.inr (arg0 :: rest)) arg0 rest rfl sym fnTy []
            s1 mv1 mh1 m1 mods1 fs _ hr1 hm1 hargs_vc hcall_fn
      by_cases hvar : ∃ fnName, fn = .var fnName
      · rcases hvar with ⟨fnName, rfl⟩
        unfold vcExprR at hvc
        cases hsp : specs fnName with
        | none => simp [hsp] at hvc
        | some spec =>
          simp only [hsp] at hvc
          rcases hvc with ⟨hsym_eq, hreg_none, hbase_none, hec_none, hfp_some, hargs_vc⟩
          have henv_none : env.lookup fnName = none := (hr.lookup_none hreg_none).trans hbase_none
          have hstep_fn : Sem.stepExprPure prog cfg env m mods (.eval .rval (.var fnName) (.callFnF args :: fs)) =
              some (.ret (.rval (.fnPtr fnName) (.fnPtr spec.retTy spec.paramTys false)) (.callFnF args :: fs), m, mods) := by
            unfold Sem.stepExprPure
            simp only [henv_none, hec_none, hfp_some, Option.map_some]
          exact WPTerm.of_exprPure rfl (WPTerm.of_exprPure hstep_fn
            (hcall_spec fnName (.fnPtr spec.retTy spec.paramTys false) spec hsp hsym_eq rfl
              s mv mh m mods hr hm hargs_vc))
      · have hnot_var : ∀ fnName, fn ≠ .var fnName := fun x hx => hvar ⟨x, hx⟩
        have hvc' : vcExprR prog cfg specs baseEnv s mv mh fn fun fv fty s1 mv1 mh1 =>
            match fv with
            | .fnPtr sym =>
              match specs sym with
              | none => False
              | some spec =>
                spec.sym = sym ∧
                fty.unqual = .fnPtr spec.retTy spec.paramTys false ∧
                vcCallArgs prog cfg specs baseEnv s1 mv1 mh1 args [] fun sArgs argVals =>
                  match Sem.coerceCallArgs sArgs.mem spec.paramTys false argVals with
                  | some coerced =>
                    spec.pre sArgs.mem sArgs.os coerced ∧
                    ∀ rv m' os', spec.post sArgs.mem sArgs.os coerced rv m' os' →
                      K rv spec.retTy { sArgs with mem := m', os := os' } [] []
                  | none => False
            | _ => False := by
          cases fn with
          | var x => exact False.elim (hnot_var x rfl)
          | _ => unfold vcExprR at hvc; exact hvc
        refine WPTerm.of_exprPure rfl ?_
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl fn)
          s mv mh m mods (.callFnF args :: fs) _ hr hm hvc' ?_
        intro fv fty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
        cases fv <;> simp only at hk1
        next sym =>
          cases hsp : specs sym with
          | none => simp [hsp] at hk1
          | some spec =>
            simp only [hsp] at hk1
            rcases hk1 with ⟨hsym_eq, hsig_eq, hargs_vc⟩
            exact hcall_spec sym fty spec hsp hsym_eq hsig_eq s1 mv1 mh1 m1 mods1 hr1 hm1 hargs_vc
    | strLit str =>
      unfold vcExprR at hvc
      rcases hvc with ⟨hsz, hpost_str⟩
      refine WPTerm.of_strLit (hd := rfl) (hsz := hsz) (fun base bid m' halloc => ?_)
      have hbid : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
      have hm' : m' = (m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)).2 :=
        (congrArg Prod.snd halloc).symm
      subst hbid hm'
      have hnot_in : m.nextBlock ∉ allSlotBlks cur outer := fun hmem =>
        Nat.lt_irrefl _ (hr.slots_absent m.nextBlock hmem).2
      have hnext_le : m.nextBlock ≤
          (m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
            (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)).2.nextBlock := by
        rw [alloc_snd_nextBlock]; exact Nat.le_succ _
      have hstack : ∀ b blk, m.blocks b = some blk → blk.kind = .stack →
          (m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
            (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)).2.blocks b = some blk := by
        intro b blk hbm _
        have hlt := lt_nextBlock_of_some hbm
        rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt hlt)]
        exact hbm
      have hr' := hr.after_call (os' := s.os) hnext_le hstack
      let strBlk : Block :=
        ⟨str.utf8ByteSize + 1, 1, .ro, .global, base, fun i => .byte ((str.toUTF8[i]?).getD 0),
          hsz, by decide, Nat.mod_one _⟩
      have hstr : StrLitPost str s.mem m.nextBlock
          (dropBlks (m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
            (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)).2 (allSlotBlks cur outer)) := by
        refine ⟨hr.nextBlock_le, by rw [dropBlks_nextBlock, alloc_snd_nextBlock], ?_, base, strBlk, ?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        · intro b hne
          by_cases hbs : b ∈ allSlotBlks cur outer
          · rw [dropBlks_blocks_mem _ _ hbs, (hr.slots_absent b hbs).1]
          · rw [dropBlks_blocks_not_mem _ _ hbs, alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne, hr.blocks_agree b hbs]
        · rw [dropBlks_blocks_not_mem _ _ hnot_in, alloc_blocks_eq]
      exact hcont _ _ { s with mem := dropBlks _ (allSlotBlks cur outer) } mv mh _ mods hr' hm
        (hpost_str m.nextBlock _ hstr)
    | addrOf sub =>
      cases sub with
      | var x =>
        unfold vcExprR at hvc
        cases hl : s.regs.lookup x with
        | some _ => simp [hl] at hvc
        | none =>
          simp only [hl] at hvc
          have henv : env.lookup x = baseEnv.lookup x := hr.lookup_none hl
          cases hbase : baseEnv.lookup x with
          | none => simp [hbase] at hvc
          | some bp =>
            rcases bp with ⟨b, ty⟩
            simp only [hbase] at hvc
            have hstep2 : Sem.stepExprPure prog cfg env m mods (.eval .lval (.var x) (.addrOfF :: fs)) =
                some (.ret (.lval b 0 ty) (.addrOfF :: fs), m, mods) := by
              unfold Sem.stepExprPure; simp [henv, hbase]
            exact WPTerm.of_exprPure rfl (WPTerm.of_exprPure hstep2
              (WPTerm.of_exprPure rfl (hcont (.ptr b 0) (.ptr ty) s mv mh m mods hr hm hvc)))
      | deref e1 =>
        unfold vcExprR at hvc
        refine WPTerm.of_exprPure rfl (WPTerm.of_exprPure rfl ?_)
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl e1)
          s mv mh m mods (.derefF .lval :: .addrOfF :: fs) _ hr hm hvc ?_
        intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
        cases hu : pty.unqual <;> simp only [hu] at hk1
        all_goals try cases hk1
        cases p <;> simp only at hk1
        all_goals try cases hk1
        next el b off =>
          have hstep_d : Sem.stepExprPure prog cfg env m1 mods1
              (.ret (.rval (.ptr b off) pty) (.derefF .lval :: .addrOfF :: fs)) =
              some (.ret (.lval b off el) (.addrOfF :: fs), m1, mods1) := by
            unfold Sem.stepExprPure; simp [hu, Sem.readPlace]
          exact WPTerm.of_exprPure hstep_d
            (WPTerm.of_exprPure rfl (hcont (.ptr b off) (.ptr el) s1 mv1 mh1 m1 mods1 hr1 hm1 hk1))
      | index base idx =>
        unfold vcExprR at hvc
        refine WPTerm.of_exprPure rfl (WPTerm.of_exprPure rfl ?_)
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl base)
          s mv mh m mods (.indexBaseF .lval idx :: .addrOfF :: fs) _ hr hm hvc ?_
        intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
        refine WPTerm.of_exprPure rfl ?_
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl idx)
          s1 mv1 mh1 m1 mods1 (.indexIdxF .lval p pty :: .addrOfF :: fs) _ hr1 hm1 hk1 ?_
        intro iv it s2 mv2 mh2 m2 mods2 hr2 hm2 hk2
        cases hu : pty.unqual <;> cases hvi : Sem.valAsInt? iv <;> simp only [hu, hvi] at hk2
        all_goals try cases hk2
        next el pi =>
          cases hadd : Sem.evalPtrAdd cfg prog.tags s2.mem p el pi.2 with
          | none => simp [hadd] at hk2
          | some pv =>
            cases pv <;> simp only [hadd] at hk2
            all_goals try cases hk2
            next b off =>
              have hadd_m := hr2.evalPtrAdd_mem hadd
              have hstep_i : Sem.stepExprPure prog cfg env m2 mods2
                  (.ret (.rval iv it) (.indexIdxF .lval p pty :: .addrOfF :: fs)) =
                  some (.ret (.lval b off el) (.addrOfF :: fs), m2, mods2) := by
                unfold Sem.stepExprPure; simp [hu, hvi, hadd_m, Sem.readPlace]
              exact WPTerm.of_exprPure hstep_i
                (WPTerm.of_exprPure rfl (hcont (.ptr b off) (.ptr el) s2 mv2 mh2 m2 mods2 hr2 hm2 hk2))
      | arrow base fld =>
        unfold vcExprR at hvc
        refine WPTerm.of_exprPure rfl (WPTerm.of_exprPure rfl ?_)
        refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl base)
          s mv mh m mods (.arrowF .lval fld :: .addrOfF :: fs) _ hr hm hvc ?_
        intro p pty s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
        cases hu : pty.unqual <;> simp only [hu] at hk1
        all_goals try cases hk1
        cases p <;> simp only at hk1
        all_goals try cases hk1
        next sty b off =>
          cases hfl : fieldLayout? prog.tags sty fld with
          | none => simp [hfl] at hk1
          | some fp =>
            simp only [hfl] at hk1
            have hstep_a : Sem.stepExprPure prog cfg env m1 mods1
                (.ret (.rval (.ptr b off) pty) (.arrowF .lval fld :: .addrOfF :: fs)) =
                some (.ret (.lval b (Int64.ofInt (off.toInt + fp.1)) fp.2) (.addrOfF :: fs), m1, mods1) := by
              unfold Sem.stepExprPure; simp [hu, hfl, Sem.readPlace]
            exact WPTerm.of_exprPure hstep_a
              (WPTerm.of_exprPure rfl
                (hcont (.ptr b (Int64.ofInt (off.toInt + fp.1))) (.ptr fp.2) s1 mv1 mh1 m1 mods1 hr1 hm1 hk1))
      | _ => unfold vcExprR at hvc; cases hvc
    | sizeOfExpr _ | member _ _ | vaStart _ _ | vaEnd _ | compoundLit _ _ | offsetOf _ _
    | bytesLit _ | fltLit _ | vaArg _ _ | stmtExpr _ | blockE _ _ | ifE _ _ _ | typesCompat _ _
    | asmE _ _ _ _ =>
      unfold vcExprR at hvc; cases hvc
  | .inr args => by
    intro arg0 rest hcons fnName fnTy done s mv mh m mods fs K hr hm hvc hcont
    subst hcons
    unfold vcCallArgs at hvc
    refine vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl arg0)
      s mv mh m mods (.callArgF fnName fnTy done rest :: fs) _ hr hm hvc ?_
    intro v1 ty1 s1 mv1 mh1 m1 mods1 hr1 hm1 hk1
    cases rest with
    | nil =>
      unfold vcCallArgs at hk1
      exact hcont _ s1 (done ++ [(v1, ty1)]) m1 hr1 (by cases v1 <;> rfl) hk1
    | cons arg1 tl =>
      refine WPTerm.of_exprPure rfl ?_
      exact vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inr (arg1 :: tl))
        arg1 tl rfl fnName fnTy (done ++ [(v1, ty1)]) s1 mv1 mh1 m1 mods1 fs K hr1 hm1 hk1 hcont
termination_by x => match x with | .inl e => sizeOf e | .inr es => sizeOf es

theorem vcExprR_sound {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {Q : Val → Mem → OSState → Prop} {cur : FrameScope} {outer : List FrameScope}
    {env : Env} {blks : List BlockId} {ctx : ExprCtx} {k : Cont}
    {e : CExpr} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {m : Mem} {mods : ModSet} {fs : List ExprFrame}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hm : ModsOK cur outer mv mh mods)
    (hvc : vcExprR prog cfg specs baseEnv s mv mh e K)
    (hcont : ∀ v ty s' mv' mh' m' mods',
      Refines prog.tags baseEnv cur outer s' env blks m' →
      ModsOK cur outer mv' mh' mods' →
      K v ty s' mv' mh' →
      WPTerm prog cfg ext Q (.running (.expr (.ret (.rval v ty) fs) ctx mods') env blks m' s'.os k)) :
    WPTerm prog cfg ext Q (.running (.expr (.eval .rval e fs) ctx mods) env blks m s.os k) :=
  vcExpr_sound_aux prog cfg specs baseEnv Q cur outer env blks ctx k (.inl e)
    s mv mh m mods fs K hr hm hvc hcont

/-! ## Helper Lemmas for Statements & Function Calls -/

theorem castVal_valScalarTyped {m : Mem} {ty : CTy} {v cv : Val}
    (hsc : isScalarPlaceTy ty = true) (hc : Sem.castVal m ty v = some cv) :
    ValScalarTyped ty cv := by
  unfold isScalarPlaceTy at hsc
  unfold ValScalarTyped
  unfold Sem.castVal Sem.ofIntCast at hc
  dsimp only at hc
  cases hu : ty.unqual with
  | int k =>
    simp only [hu] at hc ⊢
    have hv : (CTy.int k).isVoid = false := rfl
    have hk : (CTy.int k).intKind? = some k := rfl
    simp only [hv, Bool.false_eq_true, ↓reduceIte, hk] at hc
    cases v with
    | int _ _ => cases hc; exact ⟨_, rfl⟩
    | null => cases hc; exact ⟨_, rfl⟩
    | ptr b off =>
      cases hm : m.addrOf b off with
      | none => simp [hm] at hc
      | some _ => simp [hm] at hc; cases hc; exact ⟨_, rfl⟩
    | _ => simp at hc
  | enumTy tag isU =>
    simp only [hu] at hc ⊢
    have hv : (CTy.enumTy tag isU).isVoid = false := rfl
    have hk : (CTy.enumTy tag isU).intKind? = some (if isU then .u32 else .i32) := rfl
    simp only [hv, Bool.false_eq_true, ↓reduceIte, hk] at hc
    cases v with
    | int _ _ => cases hc; exact ⟨_, rfl⟩
    | null => cases hc; exact ⟨_, rfl⟩
    | ptr b off =>
      cases hm : m.addrOf b off with
      | none => simp [hm] at hc
      | some _ => simp [hm] at hc; cases hc; exact ⟨_, rfl⟩
    | _ => simp at hc
  | ptr el =>
    simp only [hu] at hc ⊢
    have hv : (CTy.ptr el).isVoid = false := rfl
    have hk : (CTy.ptr el).intKind? = none := rfl
    simp only [hv, hk, Bool.false_eq_true, ↓reduceIte] at hc
    cases v with
    | null => cases hc; exact .inl rfl
    | ptr pb poff => cases hc; exact .inr ⟨pb, poff, rfl⟩
    | int _ bv1 =>
      by_cases hz : (bv1.toNat == 0) = true
      · simp [hz] at hc; cases hc; exact .inl rfl
      · have hzf : (bv1.toNat == 0) = false := Bool.eq_false_iff.mpr hz
        simp [hzf] at hc
    | _ => simp at hc
  | fnPtr r ps var =>
    simp only [hu] at hc ⊢
    have hv : (CTy.fnPtr r ps var).isVoid = false := rfl
    have hk : (CTy.fnPtr r ps var).intKind? = none := rfl
    simp only [hv, hk, Bool.false_eq_true, ↓reduceIte] at hc
    cases v with
    | null => cases hc; exact .inl rfl
    | fnPtr sym => cases hc; exact .inr ⟨sym, rfl⟩
    | int _ bv1 =>
      by_cases hz : (bv1.toNat == 0) = true
      · simp [hz] at hc; cases hc; exact .inl rfl
      · have hzf : (bv1.toNat == 0) = false := Bool.eq_false_iff.mpr hz
        simp [hzf] at hc
    | _ => simp at hc
  | _ => simp [hu] at hsc

private theorem mapM_loop_zip_scalar (m : Mem) (params : List Param) (argVals : List (Val × CTy))
    (acc out : List Val)
    (hlen : argVals.length = params.length)
    (hsc : ∀ p ∈ params, isScalarPlaceTy p.ty = true)
    (hm : List.mapM.loop (m := Option) (fun (p : CTy × Val × CTy) => Sem.castVal m p.1 p.2.1)
      ((params.map (·.ty)).zip argVals) acc = some out) :
    ∃ bs, bs.length = params.length ∧ out = acc.reverse ++ bs ∧
      ∀ pv ∈ params.zip bs, ValScalarTyped pv.1.ty pv.2 := by
  induction params generalizing argVals acc with
  | nil =>
    cases argVals with
    | nil =>
      cases hm
      exact ⟨[], rfl, by simp, fun pv hp => by cases hp⟩
    | cons _ _ => cases hlen
  | cons p pt ih =>
    cases argVals with
    | nil => cases hlen
    | cons a atail =>
      unfold List.mapM.loop at hm
      simp only [List.map_cons, List.zip_cons_cons, bind, Option.bind] at hm
      cases hca : Sem.castVal m p.ty a.1 with
      | none => simp [hca] at hm
      | some cv =>
        simp only [hca] at hm
        have hp_sc : ValScalarTyped p.ty cv :=
          castVal_valScalarTyped (hsc p (.head _)) hca
        obtain ⟨bs, hbs_len, hout, hrest⟩ :=
          ih atail (cv :: acc) (by simpa using hlen) (fun q hq => hsc q (.tail _ hq)) hm
        refine ⟨cv :: bs, by simp [hbs_len], ?_, ?_⟩
        · simpa [List.append_assoc] using hout
        · intro pv hpv
          rcases List.mem_cons.mp hpv with rfl | htail
          · exact hp_sc
          · exact hrest pv htail

theorem coerceCallArgs_nonvar_scalar {m : Mem} {params : List Param} {argVals : List (Val × CTy)}
    {coerced : List Val}
    (hsc : ∀ p ∈ params, isScalarPlaceTy p.ty = true)
    (hco : Sem.coerceCallArgs m (params.map (·.ty)) false argVals = some coerced) :
    coerced.length = params.length ∧
    ∀ pv ∈ params.zip coerced, ValScalarTyped pv.1.ty pv.2 := by
  unfold Sem.coerceCallArgs at hco
  simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind, List.length_map] at hco
  by_cases hlen : (argVals.length == params.length) = true
  · simp only [hlen, guard_true] at hco
    have hlen_eq : argVals.length = params.length := eq_of_beq hlen
    obtain ⟨bs, hbs_len, rfl, hzip⟩ :=
      mapM_loop_zip_scalar m params argVals [] coerced hlen_eq hsc hco
    simpa [hbs_len] using hzip
  · have hlf : (argVals.length == params.length) = false := Bool.eq_false_iff.mpr hlen
    simp [hlf, guard] at hco

private theorem mapM_loop_of_valScalar (m : Mem) (params : List Param) (args acc : List Val)
    (hlen : args.length = params.length)
    (ht : ∀ pv ∈ params.zip args, ValScalarTyped pv.1.ty pv.2) :
    List.mapM.loop (m := Option) (fun (p : CTy × Val × CTy) => Sem.castVal m p.1 p.2.1)
      ((params.map (·.ty)).zip (args.map (·, .void))) acc = some (acc.reverse ++ args) := by
  induction params generalizing args acc with
  | nil =>
    cases args with
    | nil => simp [List.mapM.loop]
    | cons _ _ => cases hlen
  | cons p pt ih =>
    cases args with
    | nil => cases hlen
    | cons a atail =>
      have ha : ValScalarTyped p.ty a := ht (p, a) (.head _)
      unfold List.mapM.loop
      simp only [List.map_cons, List.zip_cons_cons, bind, Option.bind, ha.castVal_self m]
      have hrec := ih atail (a :: acc) (by simpa using hlen) (fun pv hpv => ht pv (.tail _ hpv))
      simpa [List.append_assoc] using hrec

theorem coerceCallArgs_of_valScalarTyped {m : Mem} {params : List Param} {args : List Val}
    (hlen : args.length = params.length)
    (ht : ∀ pv ∈ params.zip args, ValScalarTyped pv.1.ty pv.2) :
    Sem.coerceCallArgs m (params.map (·.ty)) false (args.map (·, .void)) = some args := by
  unfold Sem.coerceCallArgs
  simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind, List.length_map, hlen, beq_self_eq_true, guard_true]
  exact mapM_loop_of_valScalar m params args [] hlen ht

/-! ## Statement & Function Call Soundness (`vcStmt_sound`, `vcFn_call_sound`) -/

structure ContOK (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (baseEnv : Env) (Q : Val → Mem → OSState → Prop)
    (retTy : CTy) (outer : List FrameScope) (kp : ContPost) (k : Cont) : Prop where
  retTy_eq : k.topRetTy = retTy
  normal : ∀ cur s env blks m,
    Refines prog.tags baseEnv cur outer s env blks m →
    kp.normal s →
    WPTerm prog cfg ext Q (.running (.stmt .nop) env blks m s.os k)
  onBreak : ∀ cur s env blks m,
    Refines prog.tags baseEnv cur outer s env blks m →
    kp.onBreak s →
    ∃ e' b' m' k', Sem.unwindBreak m env blks k = some (e', b', m', k') ∧
      WPTerm prog cfg ext Q (.running (.stmt .nop) e' b' m' s.os k')
  onContinue : ∀ cur s env blks m,
    Refines prog.tags baseEnv cur outer s env blks m →
    kp.onContinue s →
    ∃ c? stp? b d e' b' m' k',
      Sem.unwindContinue m env blks k = some (c?, stp?, b, d, e', b', m', k') ∧
      WPTerm prog cfg ext Q (Sem.loopNext c? stp? b d e' b' m' s.os k')
  onReturn : ∀ cur s env blks m rv,
    Refines prog.tags baseEnv cur outer s env blks m →
    kp.onReturn rv s.mem s.os →
    ∃ re rb rt m' fs rctx rk,
      Sem.unwindReturn m blks k = some (re, rb, rt, m', fs, rctx, rk) ∧
      WPTerm prog cfg ext Q
        (if retTy.isVoid then
          .running (.expr (.ret (.rval .void .void) fs) rctx []) re rb m' s.os rk
         else
          .running (.expr (.ret (.rval rv retTy) fs) rctx []) re rb m' s.os rk)

theorem ContOK.stmts_nil {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    (hk : ContOK prog cfg ext baseEnv Q retTy outer kp k) :
    ContOK prog cfg ext baseEnv Q retTy outer kp (.stmts [] k) where
  retTy_eq := hk.retTy_eq
  normal := fun cur s env blks m hr hn =>
    WPTerm.of_det rfl (hk.normal cur s env blks m hr hn)
  onBreak := fun cur s env blks m hr hb => by
    unfold Sem.unwindBreak
    exact hk.onBreak cur s env blks m hr hb
  onContinue := fun cur s env blks m hr hc => by
    unfold Sem.unwindContinue
    exact hk.onContinue cur s env blks m hr hc
  onReturn := fun cur s env blks m rv hr hret => by
    unfold Sem.unwindReturn
    exact hk.onReturn cur s env blks m rv hr hret

theorem ContOK.stmts_prepend {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    (hk : ContOK prog cfg ext baseEnv Q retTy outer kp k)
    (ss : List CStmt) (kn : SymState → Prop)
    (hn : ∀ cur s env blks m,
      Refines prog.tags baseEnv cur outer s env blks m →
      kn s →
      WPTerm prog cfg ext Q (.running (.stmt .nop) env blks m s.os (.stmts ss k))) :
    ContOK prog cfg ext baseEnv Q retTy outer { kp with normal := kn } (.stmts ss k) where
  retTy_eq := hk.retTy_eq
  normal := hn
  onBreak := fun cur s env blks m hr hb => by
    unfold Sem.unwindBreak
    exact hk.onBreak cur s env blks m hr hb
  onContinue := fun cur s env blks m hr hc => by
    unfold Sem.unwindContinue
    exact hk.onContinue cur s env blks m hr hc
  onReturn := fun cur s env blks m rv hr hret => by
    unfold Sem.unwindReturn
    exact hk.onReturn cur s env blks m rv hr hret

theorem ContOK.switchCont {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    (hk : ContOK prog cfg ext baseEnv Q retTy outer kp k) :
    ContOK prog cfg ext baseEnv Q retTy outer { kp with onBreak := kp.normal } (.switchCont k) where
  retTy_eq := hk.retTy_eq
  normal := fun cur s env blks m hr hn =>
    WPTerm.of_det rfl (hk.normal cur s env blks m hr hn)
  onBreak := fun cur s env blks m hr hb =>
    ⟨env, blks, m, k, rfl, hk.normal cur s env blks m hr hb⟩
  onContinue := fun cur s env blks m hr hc => by
    unfold Sem.unwindContinue
    exact hk.onContinue cur s env blks m hr hc
  onReturn := fun cur s env blks m rv hr hret => by
    unfold Sem.unwindReturn
    exact hk.onReturn cur s env blks m rv hr hret

theorem ContOK.blockEnd {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {cur0 : FrameScope} {outer : List FrameScope}
    {s0 : SymState} {env0 : Env} {blks0 : List BlockId} {m0 : Mem}
    (hr0 : Refines prog.tags baseEnv cur0 outer s0 env0 blks0 m0)
    {kp : ContPost} {k : Cont}
    (hk : ContOK prog cfg ext baseEnv Q retTy outer kp k) :
    ContOK prog cfg ext baseEnv Q retTy (cur0 :: outer)
      { normal := fun s' => kp.normal { s' with regs := s'.regs.drop (s'.regs.length - s0.regs.length) }
        onBreak := fun s' => kp.onBreak { s' with regs := s'.regs.drop (s'.regs.length - s0.regs.length) }
        onContinue := fun s' => kp.onContinue { s' with regs := s'.regs.drop (s'.regs.length - s0.regs.length) }
        onReturn := kp.onReturn }
      (.blockEnd env0 blks0 k) := by
  have hdrop_len : ∀ cur' (s' : SymState) (m' : Mem),
      SlotsMatch prog.tags m' (allSlots cur' (cur0 :: outer)) s'.regs →
      s'.regs.length - s0.regs.length = cur'.length := by
    intro cur' s' m' hsm
    have h1 := hsm.length_eq
    have h2 := hr0.slots_match.length_eq
    have hall : (allSlots cur' (cur0 :: outer)).length = cur'.length + (allSlots cur0 outer).length := by
      simp [allSlots]
    omega
  refine ⟨hk.retTy_eq, ?_, ?_, ?_, ?_⟩
  · intro cur' s' env' blks' m' hr' hn
    have hlen_eq := hdrop_len cur' s' m' hr'.slots_match
    dsimp only at hn
    rw [hlen_eq] at hn
    rw [hr'.blks_eq]
    refine WPTerm.of_det rfl ?_
    have hrex := hr'.exit_block
    rw [← hr0.env_eq, ← hr0.blks_eq] at hrex
    exact hk.normal cur0 { s' with regs := s'.regs.drop cur'.length } env0 blks0 (m'.freeStack cur'.blks)
      hrex hn
  · intro cur' s' env' blks' m' hr' hb
    have hlen_eq := hdrop_len cur' s' m' hr'.slots_match
    dsimp only at hb
    rw [hlen_eq] at hb
    rw [hr'.blks_eq]
    obtain ⟨e', b', m'', k', hu, hw⟩ :=
      hk.onBreak cur0 { s' with regs := s'.regs.drop cur'.length } env0 blks0 (m'.freeStack cur'.blks)
        (hr0.env_eq ▸ hr0.blks_eq ▸ hr'.exit_block) hb
    refine ⟨e', b', m'', k', ?_, hw⟩
    unfold Sem.unwindBreak
    exact hu
  · intro cur' s' env' blks' m' hr' hc
    have hlen_eq := hdrop_len cur' s' m' hr'.slots_match
    dsimp only at hc
    rw [hlen_eq] at hc
    rw [hr'.blks_eq]
    obtain ⟨c?, stp?, b, d, e', b', m'', k', hu, hw⟩ :=
      hk.onContinue cur0 { s' with regs := s'.regs.drop cur'.length } env0 blks0 (m'.freeStack cur'.blks)
        (hr0.env_eq ▸ hr0.blks_eq ▸ hr'.exit_block) hc
    refine ⟨c?, stp?, b, d, e', b', m'', k', ?_, hw⟩
    unfold Sem.unwindContinue
    exact hu
  · intro cur' s' env' blks' m' rv hr' hret
    rw [hr'.blks_eq]
    obtain ⟨re, rb, rt, m'', fs, rctx, rk, hu, hw⟩ :=
      hk.onReturn cur0 { s' with regs := s'.regs.drop cur'.length }
        (slotsEnv (allSlots cur0 outer) baseEnv) cur0.blks (m'.freeStack cur'.blks) rv
        (hr'.exit_block) hret
    refine ⟨re, rb, rt, m'', fs, rctx, rk, ?_, hw⟩
    unfold Sem.unwindReturn
    rwa [← hr0.blks_eq] at hu

theorem ContOK.callFrame {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {fn : FnDef} {m0 : Mem} {os0 : OSState} {args : List Val}
    {post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hpost_ext : ∀ rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (re : Env) (rb : List BlockId) (fs : List ExprFrame) (ctx : ExprCtx) (k : Cont)
    (hcont : ∀ rv m' os', post m0 os0 args rv m' os' →
      WPTerm prog cfg ext Q (.running (.expr (.ret (.rval rv fn.retTy) fs) ctx []) re rb m' os' k)) :
    ContOK prog cfg ext baseEnv Q fn.retTy []
      { normal := fun s' =>
          if fn.retTy.isVoid then post m0 os0 args .void s'.mem s'.os
          else post m0 os0 args .undef s'.mem s'.os
        onBreak := fun _ => False
        onContinue := fun _ => False
        onReturn := fun rv m' os' => post m0 os0 args rv m' os' }
      (.callFrame re rb fn.retTy fn.body fs ctx k) where
  retTy_eq := rfl
  normal := fun cur' s' env' blks' m' hr' hn => by
    obtain ⟨hnb, hle, heq⟩ := hr'.free_all_scopes
    dsimp only [Refines.freeAllScopes] at hnb heq
    rw [← hr'.blks_eq] at hnb heq
    cases hv : fn.retTy.isVoid with
    | true =>
      simp only [hv, ↓reduceIte] at hn
      have hp' := hpost_ext .void s'.mem (m'.freeStack blks') s'.os (hnb ▸ hle) heq hn
      refine WPTerm.of_det ?_ (hcont .void (m'.freeStack blks') s'.os hp')
      unfold Sem.stepDet; simp [hv]
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hn
      have hp' := hpost_ext .undef s'.mem (m'.freeStack blks') s'.os (hnb ▸ hle) heq hn
      refine WPTerm.of_det ?_ (hcont .undef (m'.freeStack blks') s'.os hp')
      unfold Sem.stepDet; simp [hv]
  onBreak := fun _ _ _ _ _ _ hb => False.elim hb
  onContinue := fun _ _ _ _ _ _ hc => False.elim hc
  onReturn := fun cur' s' env' blks' m' rv hr' hret => by
    obtain ⟨hnb, hle, heq⟩ := hr'.free_all_scopes
    dsimp only [Refines.freeAllScopes] at hnb heq
    rw [← hr'.blks_eq] at hnb heq
    have hp' := hpost_ext rv s'.mem (m'.freeStack blks') s'.os (hnb ▸ hle) heq hret
    refine ⟨re, rb, fn.retTy, m'.freeStack blks', fs, ctx, k, rfl, ?_⟩
    cases hv : fn.retTy.isVoid with
    | true =>
      rcases hret_ty with hfalse | ⟨hvoid, hrv_void⟩
      · rw [hv] at hfalse; cases hfalse
      · have hrv := hrv_void m0 os0 args rv (m'.freeStack blks') s'.os hp'
        simpa [hv, hvoid, hrv] using hcont rv (m'.freeStack blks') s'.os hp'
    | false =>
      simpa [hv] using hcont rv (m'.freeStack blks') s'.os hp'

theorem vcDeclList_sound {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {Q : Val → Mem → OSState → Prop} {retTy : CTy} {outer : List FrameScope}
    {kp : ContPost} {k : Cont} (hk : ContOK prog cfg ext baseEnv Q retTy outer kp k)
    (ds : List VarDecl) {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} :
    Refines prog.tags baseEnv cur outer s env blks m →
    vcDeclList prog cfg specs baseEnv kp ds s →
    WPTerm prog cfg ext Q (.running (.stmt (.decls ds)) env blks m s.os k) := by
  induction ds generalizing cur s env blks m with
  | nil =>
    intro hr hvc
    unfold vcDeclList at hvc
    exact WPTerm.of_det rfl (hk.normal cur s env blks m hr hvc)
  | cons d rest ih =>
    intro hr hvc
    unfold vcDeclList at hvc
    by_cases hs : d.isStatic = true
    · simp only [hs, ↓reduceIte] at hvc
      refine WPTerm.of_det ?_ (ih hr hvc)
      unfold Sem.stepDet; simp [hs]
    · have hsf : d.isStatic = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hvc
      cases hi : d.init? with
      | none =>
        simp only [hi] at hvc
        rcases hvc with ⟨hsz, hal, hrest⟩
        have hdet : Sem.stepDet prog cfg (.running (.stmt (.decls (d :: rest))) env blks m s.os k) =
            some (.allocLocal d none rest env blks m s.os k) := by
          unfold Sem.stepDet; simp [hsf, hi]
        refine WPTerm.of_localDecl_none hdet hsz hal (fun base bid m1 hba halloc => ?_)
        exact ih (s := { s with regs := (d.name, .undef, d.ty) :: s.regs })
          (hr.alloc_none (x := d.name) hsz hal hba halloc) hrest
      | some init =>
        cases init with
        | expr e =>
          simp only [hi] at hvc
          have hdet1 : Sem.stepDet prog cfg (.running (.stmt (.decls (d :: rest))) env blks m s.os k) =
              some (.next (.running (.expr (.eval .rval e []) (.varInit d rest) []) env blks m s.os k)) := by
            unfold Sem.stepDet; simp [hsf, hi]
          refine WPTerm.of_det hdet1 ?_
          refine vcExprR_sound hr (ModsOK.nil cur outer [] []) hvc ?_
          intro rv rty s1 mv1 mh1 m1 mods1 hr1 _ hcastVC
          obtain ⟨cv, hcast, hsz, hal, ht, hk_all⟩ := vcCast_sound hr1 hcastVC
          have hdet2 : Sem.stepDet prog cfg
              (.running (.expr (.ret (.rval rv rty) []) (.varInit d rest) mods1) env blks m1 s1.os k) =
              some (.allocLocal d (some (.rval rv rty)) rest env blks m1 s1.os k) := by
            cases rv <;> rfl
          refine WPTerm.of_localDecl_some hdet2 hsz hal (fun base bid m_al hba halloc => ?_)
          have hagree : ∀ b blk, m1.blocks b = some blk → m_al.blocks b = some blk := by
            intro b blk hb
            have hne : b ≠ m1.nextBlock := fun heq => by
              have hfresh := m1.fresh b (Nat.le_of_eq heq.symm)
              rw [hb] at hfresh; cases hfresh
            have hm_al : m_al = (m1.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
                .rw .stack base (fun _ => .undef) hsz hal hba).2 := (congrArg Prod.snd halloc).symm
            rw [hm_al, alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne, hb]
          have hcast_al : Sem.castVal m_al d.ty.stripConst rv = some cv :=
            castVal_of_blocks_agree hagree hcast
          obtain ⟨m2, hwm, hr2⟩ := hr1.alloc_some_writeVal (x := d.name) ht hsz hal hba halloc
          have hts : ValScalarTyped d.ty.stripConst cv := by
            unfold ValScalarTyped at ht ⊢; rwa [stripConst_unqual]
          have hwp := writePlace_rval_cast (tags := prog.tags) (vty := rty) hts hcast_al hwm
          exact ⟨.rval cv d.ty.stripConst, m2, hwp,
            ih (s := { s1 with regs := (d.name, cv, d.ty) :: s1.regs }) hr2 (vcBindVal_elim hk_all)⟩
        | _ => simp [hi] at hvc

theorem vcStmt_sound_aux {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig)
    (specs : SpecEnv prog cfg ext) (baseEnv : Env)
    (Q : Val → Mem → OSState → Prop) (retTy : CTy) :
    (x : AnnStmt ⊕ List AnnStmt) →
      match x with
      | .inl stmt =>
        ∀ outer kp k cur s env blks m,
          ContOK prog cfg ext baseEnv Q retTy outer kp k →
          Refines prog.tags baseEnv cur outer s env blks m →
          vcStmt prog cfg specs baseEnv retTy kp s stmt →
          WPTerm prog cfg ext Q (.running (.stmt stmt.erase) env blks m s.os k)
      | .inr ss =>
        ∀ outer kp k cur s env blks m,
          ContOK prog cfg ext baseEnv Q retTy outer kp k →
          Refines prog.tags baseEnv cur outer s env blks m →
          vcStmtList prog cfg specs baseEnv retTy kp s ss →
          WPTerm prog cfg ext Q (.running (.stmt .nop) env blks m s.os (.stmts (AnnStmt.eraseList ss) k))
  | .inl stmt => by
    intro outer kp k cur s env blks m hk hr hvc
    cases stmt with
    | nop =>
      unfold vcStmt at hvc
      exact hk.normal cur s env blks m hr hvc
    | expr e =>
      unfold vcStmt at hvc
      refine WPTerm.of_det rfl ?_
      refine vcExprR_sound hr (ModsOK.nil cur outer [] []) hvc ?_
      intro v _ s1 _ _ m1 _ hr1 _ hkn
      exact WPTerm.of_det (by cases v <;> rfl) (hk.normal cur s1 env blks m1 hr1 hkn)
    | decl d =>
      unfold vcStmt at hvc
      refine WPTerm.of_det rfl ?_
      exact vcDeclList_sound hk [d] hr hvc
    | decls ds =>
      unfold vcStmt at hvc
      exact vcDeclList_sound hk ds hr hvc
    | block ss =>
      cases ss with
      | nil =>
        unfold vcStmt at hvc
        exact WPTerm.of_det rfl (hk.normal cur s env blks m hr hvc)
      | cons hd tl =>
        unfold vcStmt at hvc
        dsimp only at hvc
        let kBlk : ContPost :=
          { normal := fun s' => kp.normal { s' with regs := s'.regs.drop (s'.regs.length - s.regs.length) }
            onBreak := fun s' => kp.onBreak { s' with regs := s'.regs.drop (s'.regs.length - s.regs.length) }
            onContinue := fun s' => kp.onContinue { s' with regs := s'.regs.drop (s'.regs.length - s.regs.length) }
            onReturn := kp.onReturn }
        have hkBlk := ContOK.blockEnd hr hk
        have hrEnter := hr.enter_block
        cases tl with
        | nil =>
          unfold vcStmtList at hvc
          dsimp only [AnnStmt.erase, AnnStmt.eraseList]
          refine WPTerm.of_det (by unfold Sem.stepDet; rfl) ?_
          exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl hd)
            (cur :: outer) kBlk (.blockEnd env blks k) [] s env [] m hkBlk hrEnter hvc
        | cons t1 ts =>
          unfold vcStmtList at hvc
          dsimp only [AnnStmt.erase, AnnStmt.eraseList]
          refine WPTerm.of_det (by unfold Sem.stepDet; simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
          let kn : SymState → Prop := fun s1 => vcStmtList prog cfg specs baseEnv retTy kBlk s1 (t1 :: ts)
          have hkRest := hkBlk.stmts_prepend (AnnStmt.eraseList (t1 :: ts)) kn
            (fun cur1 s1 env1 blks1 m1 hr1 hkn1 =>
              vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inr (t1 :: ts))
                (cur :: outer) kBlk (.blockEnd env blks k) cur1 s1 env1 blks1 m1 hkBlk hr1 hkn1)
          exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl hd)
            (cur :: outer) { kBlk with normal := kn } (.stmts (AnnStmt.eraseList (t1 :: ts)) (.blockEnd env blks k))
            [] s env [] m hkRest hrEnter hvc
    | ifStmt c t f? =>
      unfold vcStmt at hvc
      rw [AnnStmt.erase_ifStmt]
      refine WPTerm.of_det rfl ?_
      refine vcExprR_sound hr (ModsOK.nil cur outer [] []) hvc ?_
      intro vc _ s1 _ _ m1 _ hr1 _ hbr
      obtain ⟨b, hb_truth, ht, hf⟩ := vcBranch_elim hbr
      refine WPTerm.of_det (by cases vc <;> (unfold Sem.stepDet; simp [hb_truth]; try rfl)) ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases f? with
        | none => exact hk.normal cur s1 env blks m1 hr1 (hf rfl)
        | some f =>
          exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl f)
            outer kp k cur s1 env blks m1 hk hr1 (hf rfl)
      · simp only [↓reduceIte]
        exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl t)
          outer kp k cur s1 env blks m1 hk hr1 (ht rfl)
    | ifJoin c t f? J =>
      unfold vcStmt at hvc
      rw [AnnStmt.erase_ifJoin]
      refine WPTerm.of_det rfl ?_
      refine vcExprR_sound hr (ModsOK.nil cur outer [] []) hvc ?_
      intro vc _ s1 _ _ m1 _ hr1 _ ⟨hbr, hJoin⟩
      have hkJoin : ContOK prog cfg ext baseEnv Q retTy outer { kp with normal := J } k :=
        ⟨hk.retTy_eq, fun cur' s' env' blks' m' hr' hj => hk.normal cur' s' env' blks' m' hr' (hJoin s' hj),
         hk.onBreak, hk.onContinue, hk.onReturn⟩
      obtain ⟨b, hb_truth, ht, hf⟩ := vcBranch_elim hbr
      refine WPTerm.of_det (by cases vc <;> (unfold Sem.stepDet; simp [hb_truth]; try rfl)) ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases f? with
        | none => exact hkJoin.normal cur s1 env blks m1 hr1 (hf rfl)
        | some f =>
          exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl f)
            outer { kp with normal := J } k cur s1 env blks m1 hkJoin hr1 (hf rfl)
      · simp only [↓reduceIte]
        exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl t)
          outer { kp with normal := J } k cur s1 env blks m1 hkJoin hr1 (ht rfl)
    | whileLoop c body Inv meas =>
      unfold vcStmt at hvc
      rcases hvc with ⟨hinv0, hstep_vc⟩
      let CInv : Nat → Env → List BlockId → Mem → OSState → Prop := fun n env' blks' m' os' =>
        ∃ cur' s', s'.os = os' ∧ Refines prog.tags baseEnv cur' outer s' env' blks' m' ∧ Inv s n s'
      refine WPTerm.while_wf CInv (n0 := meas s) ⟨cur, s, rfl, hr, hinv0⟩ ?_
      rintro n env' blks' m' os' ⟨cur', s1, rfl, hr1, hinv1⟩ hih
      refine vcExprR_sound hr1 (ModsOK.nil cur' outer [] []) (hstep_vc n s1 hinv1) ?_
      intro vc _ s2 _ _ m2 _ hr2 _ hbr
      obtain ⟨b, hb_truth, ht, hf⟩ := vcBranch_elim hbr
      refine WPTerm.of_det (by cases vc <;> (unfold Sem.stepDet; simp [hb_truth]; try rfl)) ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hk.normal cur' s2 env' blks' m2 hr2 (hf rfl)
      · simp only [↓reduceIte]
        let kLoop : ContPost :=
          { normal := fun s3 => meas s3 < n ∧ Inv s (meas s3) s3
            onBreak := kp.normal
            onContinue := fun s3 => meas s3 < n ∧ Inv s (meas s3) s3
            onReturn := kp.onReturn }
        have hkLoop : ContOK prog cfg ext baseEnv Q retTy outer kLoop
            (.loop (some c) none body.erase false k) := by
          refine ⟨hk.retTy_eq, ?_, ?_, ?_, ?_⟩
          · intro cur3 s3 env3 blks3 m3 hr3 ⟨hlt, hinv3⟩
            refine WPTerm.of_det rfl ?_
            exact hih (meas s3) env3 blks3 m3 s3.os hlt ⟨cur3, s3, rfl, hr3, hinv3⟩
          · intro cur3 s3 env3 blks3 m3 hr3 hb3
            exact ⟨env3, blks3, m3, k, rfl, hk.normal cur3 s3 env3 blks3 m3 hr3 hb3⟩
          · intro cur3 s3 env3 blks3 m3 hr3 ⟨hlt, hinv3⟩
            refine ⟨some c, none, body.erase, false, env3, blks3, m3, k, rfl, ?_⟩
            exact hih (meas s3) env3 blks3 m3 s3.os hlt ⟨cur3, s3, rfl, hr3, hinv3⟩
          · intro cur3 s3 env3 blks3 m3 rv hr3 hret3
            unfold Sem.unwindReturn
            exact hk.onReturn cur3 s3 env3 blks3 m3 rv hr3 hret3
        exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl body)
          outer kLoop (.loop (some c) none body.erase false k) cur' s2 env' blks' m2 hkLoop hr2 (ht rfl)
    | doWhileLoop body c Inv meas =>
      unfold vcStmt at hvc
      rcases hvc with ⟨hinv0, hstep_vc⟩
      let CInv : Nat → Env → List BlockId → Mem → OSState → Prop := fun n env' blks' m' os' =>
        ∃ cur' s', s'.os = os' ∧ Refines prog.tags baseEnv cur' outer s' env' blks' m' ∧ Inv s n s'
      refine WPTerm.doWhile_wf CInv (n0 := meas s) ⟨cur, s, rfl, hr, hinv0⟩ ?_
      rintro n env' blks' m' os' ⟨cur', s1, rfl, hr1, hinv1⟩ hih
      let afterBody : SymState → Prop := fun s2 =>
        vcExprR prog cfg specs baseEnv s2 [] [] c fun vc _ s3 _ _ =>
          vcBranch vc (meas s3 < n ∧ Inv s (meas s3) s3) (kp.normal s3)
      let kLoop : ContPost :=
        { normal := afterBody
          onBreak := kp.normal
          onContinue := afterBody
          onReturn := kp.onReturn }
      have hafter : ∀ cur2 s2 env2 blks2 m2,
          Refines prog.tags baseEnv cur2 outer s2 env2 blks2 m2 →
          afterBody s2 →
          WPTerm prog cfg ext Q
            (.running (.expr (.eval .rval c []) (.doWhileCond body.erase c) []) env2 blks2 m2 s2.os k) := by
        intro cur2 s2 env2 blks2 m2 hr2 hab
        refine vcExprR_sound hr2 (ModsOK.nil cur2 outer [] []) hab ?_
        intro vc _ s3 _ _ m3 _ hr3 _ hbr
        obtain ⟨b, hb_truth, ht, hf⟩ := vcBranch_elim hbr
        refine WPTerm.of_det (by cases vc <;> (unfold Sem.stepDet; simp [hb_truth]; try rfl)) ?_
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hk.normal cur2 s3 env2 blks2 m3 hr3 (hf rfl)
        · simp only [↓reduceIte]
          have hbranch := ht rfl
          exact hih (meas s3) env2 blks2 m3 s3.os hbranch.1 ⟨cur2, s3, rfl, hr3, hbranch.2⟩
      have hkLoop : ContOK prog cfg ext baseEnv Q retTy outer kLoop
          (.loop (some c) none body.erase true k) := by
        refine ⟨hk.retTy_eq, ?_, ?_, ?_, ?_⟩
        · intro cur2 s2 env2 blks2 m2 hr2 hab
          exact WPTerm.of_det rfl (hafter cur2 s2 env2 blks2 m2 hr2 hab)
        · intro cur2 s2 env2 blks2 m2 hr2 hb2
          exact ⟨env2, blks2, m2, k, rfl, hk.normal cur2 s2 env2 blks2 m2 hr2 hb2⟩
        · intro cur2 s2 env2 blks2 m2 hr2 hab
          refine ⟨some c, none, body.erase, true, env2, blks2, m2, k, rfl, ?_⟩
          exact hafter cur2 s2 env2 blks2 m2 hr2 hab
        · intro cur2 s2 env2 blks2 m2 rv hr2 hret2
          unfold Sem.unwindReturn
          exact hk.onReturn cur2 s2 env2 blks2 m2 rv hr2 hret2
      exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl body)
        outer kLoop (.loop (some c) none body.erase true k) cur' s1 env' blks' m' hkLoop hr1 (hstep_vc n s1 hinv1)
    | forLoop init? cond? step? body Inv meas =>
      revert hvc
      let proveLoop : ∀ s0 env0 blks0 m0 cur0,
          Refines prog.tags baseEnv cur0 outer s0 env0 blks0 m0 →
          (Inv s0 (meas s0) s0 ∧
            ∀ n s1, Inv s0 n s1 →
              let stepCheck := fun (s3 : SymState) =>
                match step? with
                | none => meas s3 < n ∧ Inv s0 (meas s3) s3
                | some stp =>
                  vcExprR prog cfg specs baseEnv s3 [] [] stp fun _ _ s4 _ _ =>
                    meas s4 < n ∧ Inv s0 (meas s4) s4
              let kBody : ContPost :=
                { normal := stepCheck
                  onBreak := kp.normal
                  onContinue := stepCheck
                  onReturn := kp.onReturn }
              match cond? with
              | none => vcStmt prog cfg specs baseEnv retTy kBody s1 body
              | some c =>
                vcExprR prog cfg specs baseEnv s1 [] [] c fun vc _ s2 _ _ =>
                  vcBranch vc
                    (vcStmt prog cfg specs baseEnv retTy kBody s2 body)
                    (kp.normal s2)) →
          WPTerm prog cfg ext Q
            (forLoopEntry cond? step? body.erase env0 blks0 m0 s0.os k) := by
        intro s0 env0 blks0 m0 cur0 hr0 ⟨hinv0, hstep_vc⟩
        have hwf : ∀ n env' blks' m' os',
            (∃ cur' s', s'.os = os' ∧ Refines prog.tags baseEnv cur' outer s' env' blks' m' ∧ Inv s0 n s') →
            WPTerm prog cfg ext Q
              (forLoopEntry cond? step? body.erase env' blks' m' os' k) := by
          intro n
          induction n using Nat.strongRecOn with
          | ind n ih =>
            rintro env' blks' m' os' ⟨cur', s1, rfl, hr1, hinv1⟩
            let stepCheck : SymState → Prop := fun s3 =>
              match step? with
              | none => meas s3 < n ∧ Inv s0 (meas s3) s3
              | some stp =>
                vcExprR prog cfg specs baseEnv s3 [] [] stp fun _ _ s4 _ _ =>
                  meas s4 < n ∧ Inv s0 (meas s4) s4
            let kBody : ContPost :=
              { normal := stepCheck
                onBreak := kp.normal
                onContinue := stepCheck
                onReturn := kp.onReturn }
            have hstepCheck : ∀ cur3 s3 env3 blks3 m3,
                Refines prog.tags baseEnv cur3 outer s3 env3 blks3 m3 →
                stepCheck s3 →
                WPTerm prog cfg ext Q
                  (Sem.loopNext cond? step? body.erase false env3 blks3 m3 s3.os k) := by
              intro cur3 s3 env3 blks3 m3 hr3 hsc
              dsimp only [stepCheck] at hsc
              cases step? with
              | none =>
                dsimp only [Sem.loopNext]
                cases cond? with
                | none =>
                  exact ih (meas s3) hsc.1 env3 blks3 m3 s3.os ⟨cur3, s3, rfl, hr3, hsc.2⟩
                | some c =>
                  exact ih (meas s3) hsc.1 env3 blks3 m3 s3.os ⟨cur3, s3, rfl, hr3, hsc.2⟩
              | some stp =>
                dsimp only [Sem.loopNext]
                refine vcExprR_sound hr3 (ModsOK.nil cur3 outer [] []) hsc ?_
                intro rv' _ s4 _ _ m4 _ hr4 _ ⟨hlt, hinv4⟩
                refine WPTerm.of_det ?_ (ih (meas s4) hlt env3 blks3 m4 s4.os ⟨cur3, s4, rfl, hr4, hinv4⟩)
                cases cond? <;> (unfold Sem.stepDet forLoopEntry; simp)
            have hkBody : ContOK prog cfg ext baseEnv Q retTy outer kBody
                (.loop cond? step? body.erase false k) := by
              refine ⟨hk.retTy_eq, ?_, ?_, ?_, ?_⟩
              · intro cur3 s3 env3 blks3 m3 hr3 hsc
                exact WPTerm.of_det rfl (hstepCheck cur3 s3 env3 blks3 m3 hr3 hsc)
              · intro cur3 s3 env3 blks3 m3 hr3 hb3
                exact ⟨env3, blks3, m3, k, rfl, hk.normal cur3 s3 env3 blks3 m3 hr3 hb3⟩
              · intro cur3 s3 env3 blks3 m3 hr3 hsc
                exact ⟨cond?, step?, body.erase, false, env3, blks3, m3, k, rfl,
                  hstepCheck cur3 s3 env3 blks3 m3 hr3 hsc⟩
              · intro cur3 s3 env3 blks3 m3 rv hr3 hret3
                unfold Sem.unwindReturn
                exact hk.onReturn cur3 s3 env3 blks3 m3 rv hr3 hret3
            have hvc_s1 := hstep_vc n s1 hinv1
            cases cond? with
            | none =>
              dsimp only [forLoopEntry]
              exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl body)
                outer kBody (.loop none step? body.erase false k) cur' s1 env' blks' m'
                hkBody hr1 hvc_s1
            | some c =>
              dsimp only [forLoopEntry]
              refine vcExprR_sound hr1 (ModsOK.nil cur' outer [] []) hvc_s1 ?_
              intro vc _ s2 _ _ m2 _ hr2 _ hbr
              obtain ⟨b, hb_truth, ht, hf⟩ := vcBranch_elim hbr
              refine WPTerm.of_det (by cases vc <;> (unfold Sem.stepDet; simp [hb_truth]; try rfl)) ?_
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact hk.normal cur' s2 env' blks' m2 hr2 (hf rfl)
              · simp only [↓reduceIte]
                exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl body)
                  outer kBody (.loop (some c) step? body.erase false k) cur' s2 env' blks' m2
                  hkBody hr2 (ht rfl)
        exact hwf (meas s0) env0 blks0 m0 s0.os ⟨cur0, s0, rfl, hr0, hinv0⟩
      intro hvc
      unfold vcStmt at hvc
      dsimp only at hvc
      rw [AnnStmt.erase_forLoop]
      cases init? with
      | none =>
        dsimp only at hvc
        refine WPTerm.of_det ?_ (proveLoop s env blks m cur hr hvc)
        cases cond? <;> (unfold Sem.stepDet forLoopEntry; simp)
      | some init =>
        dsimp only at hvc
        refine WPTerm.of_det rfl ?_
        refine vcExprR_sound hr (ModsOK.nil cur outer [] []) hvc ?_
        intro rv _ s0 _ _ m0 _ hr0 _ hloop
        refine WPTerm.of_det ?_ (proveLoop s0 env blks m0 cur hr0 hloop)
        cases cond? <;> (unfold Sem.stepDet forLoopEntry; simp)
    | switchStmt scrut body =>
      unfold vcStmt at hvc
      refine WPTerm.of_det rfl ?_
      refine vcExprR_sound hr (ModsOK.nil cur outer [] []) hvc ?_
      intro v _ s1 _ _ m1 _ hr1 _ ⟨k_int, iv, hvis, hsw⟩
      split at hsw
      · next hnone =>
        rcases hsw with ⟨hnone_e, hkn⟩
        refine WPTerm.of_det ?_ (hk.normal cur s1 env blks m1 hr1 hkn)
        cases v <;> (unfold Sem.stepDet; simp [hvis, hnone_e]; try rfl)
      · next tgt htgt =>
        rcases hsw with ⟨hsome, hsub⟩
        have hlt : sizeOf tgt < sizeOf body := AnnStmt.findSwitchAnnTarget_sizeOf_lt htgt
        exact WPTerm.of_det
          (by cases v <;> (unfold Sem.stepDet; simp [hvis, hsome]; try rfl))
          (vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl tgt)
            outer { kp with onBreak := kp.normal } (.switchCont k) cur s1 env blks m1 hk.switchCont hr1 hsub)
    | caseStmt _ body =>
      unfold vcStmt at hvc
      refine WPTerm.of_det rfl ?_
      exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl body) outer kp k cur s env blks m hk hr hvc
    | defaultStmt body =>
      unfold vcStmt at hvc
      refine WPTerm.of_det rfl ?_
      exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl body) outer kp k cur s env blks m hk hr hvc
    | breakStmt =>
      unfold vcStmt at hvc
      obtain ⟨e', b', m', k', hu, hw⟩ := hk.onBreak cur s env blks m hr hvc
      refine WPTerm.of_det ?_ hw
      unfold Sem.stepDet; simp [hu]
    | continueStmt =>
      unfold vcStmt at hvc
      obtain ⟨c?, stp?, b, d, e', b', m', k', hu, hw⟩ := hk.onContinue cur s env blks m hr hvc
      refine WPTerm.of_det ?_ hw
      unfold Sem.stepDet; simp [hu]
    | returnStmt val? =>
      cases val? with
      | none =>
        unfold vcStmt at hvc
        rcases hvc with ⟨hvoid, hret⟩
        obtain ⟨re, rb, rt, m', fs, rctx, rk, hu, hw⟩ := hk.onReturn cur s env blks m .void hr hret
        simp only [hvoid, ↓reduceIte] at hw
        refine WPTerm.of_det ?_ hw
        rw [AnnStmt.erase_returnStmt]
        unfold Sem.stepDet
        dsimp only
        rw [hk.retTy_eq, hvoid]
        simp only [↓reduceIte, hu]
      | some e =>
        unfold vcStmt at hvc
        refine WPTerm.of_det rfl ?_
        refine vcExprR_sound hr (ModsOK.nil cur outer [] []) hvc ?_
        intro rv rty s1 _ _ m1 _ hr1 _ hretVC
        by_cases hv : retTy.isVoid = true
        · simp only [hv, ↓reduceIte] at hretVC
          obtain ⟨re, rb, rt, m', fs, rctx, rk, hu, hw⟩ := hk.onReturn cur s1 env blks m1 .void hr1 hretVC
          simp only [hv, ↓reduceIte] at hw
          refine WPTerm.of_det ?_ hw
          cases rv <;> (unfold Sem.stepDet; dsimp only; rw [hk.retTy_eq, hv]; simp only [↓reduceIte, hu]; try rfl)
        · have hvf : retTy.isVoid = false := Bool.eq_false_iff.mpr hv
          simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hretVC
          obtain ⟨cv, hcast, hk_cv⟩ := vcCast_sound hr1 hretVC
          obtain ⟨re, rb, rt, m', fs, rctx, rk, hu, hw⟩ := hk.onReturn cur s1 env blks m1 cv hr1 hk_cv
          simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hw
          refine WPTerm.of_det ?_ hw
          cases rv <;> (unfold Sem.stepDet; dsimp only [Option.bind]; rw [hk.retTy_eq, hvf]; simp only [Bool.false_eq_true, ↓reduceIte, hcast, hu, Option.map_some]; try rfl)
  | .inr ss => by
    intro outer kp k cur s env blks m hk hr hvc
    cases ss with
    | nil =>
      unfold vcStmtList at hvc
      exact WPTerm.of_det rfl (hk.normal cur s env blks m hr hvc)
    | cons hd tl =>
      cases tl with
      | nil =>
        unfold vcStmtList at hvc
        refine WPTerm.of_det rfl ?_
        exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl hd)
          outer kp (.stmts [] k) cur s env blks m hk.stmts_nil hr hvc
      | cons t1 ts =>
        unfold vcStmtList at hvc
        refine WPTerm.of_det rfl ?_
        let kn : SymState → Prop := fun s1 => vcStmtList prog cfg specs baseEnv retTy kp s1 (t1 :: ts)
        have hkRest := hk.stmts_prepend (AnnStmt.eraseList (t1 :: ts)) kn
          (fun cur1 s1 env1 blks1 m1 hr1 hkn1 =>
            vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inr (t1 :: ts))
              outer kp k cur1 s1 env1 blks1 m1 hk hr1 hkn1)
        exact vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl hd)
          outer { kp with normal := kn } (.stmts (AnnStmt.eraseList (t1 :: ts)) k) cur s env blks m hkRest hr hvc
termination_by x => match x with | .inl stmt => sizeOf stmt | .inr ss => sizeOf ss

theorem vcStmt_sound {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {Q : Val → Mem → OSState → Prop} {retTy : CTy} {outer : List FrameScope}
    {kp : ContPost} {k : Cont} (hk : ContOK prog cfg ext baseEnv Q retTy outer kp k)
    {stmt : AnnStmt} {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hvc : vcStmt prog cfg specs baseEnv retTy kp s stmt) :
    WPTerm prog cfg ext Q (.running (.stmt stmt.erase) env blks m s.os k) :=
  vcStmt_sound_aux prog cfg specs baseEnv Q retTy (.inl stmt) outer kp k cur s env blks m hk hr hvc

private theorem list_map_param_pair_eq (pvs : List (Param × Val)) :
    pvs.map (fun (p, v) => (p.name, v, p.ty)) = pvs.map (fun pv => (pv.1.name, pv.2, pv.1.ty)) := by
  induction pvs with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨p, v⟩; exact congrArg ((p.name, v, p.ty) :: ·) ih

theorem vcFn_call_sound {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext}
    {fn : FnDef} {annBody : AnnStmt}
    {pre : Mem → OSState → List Val → Prop}
    {post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hfn : prog.fns fn.name = some fn)
    (hnonvar : fn.variadic = false)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hparams_sc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (herase : annBody.erase = fn.body)
    (hvc : vcFn prog cfg specs fn annBody pre post)
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os',
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    {s : RunState} {fnTy : CTy} {argVals : List (Val × CTy)} {args : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop}
    (hdet : Sem.stepDet prog cfg s = some (.callFn fn.name fnTy argVals fs ctx env blks m os k))
    (hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) false argVals = some args)
    (hpre : pre m os args)
    (hcont : ∀ rv m' os', post m os args rv m' os' →
      WPTerm prog cfg ext Q (.running (.expr (.ret (.rval rv fn.retTy) fs) ctx []) env blks m' os' k)) :
    WPTerm prog cfg ext Q s := by
  obtain ⟨hlen, hvt⟩ := coerceCallArgs_nonvar_scalar hparams_sc hco
  have htake : args.take fn.params.length = args := List.take_of_length_le (Nat.le_of_eq hlen)
  have hwit := pushCallParams_exists_of_scalar prog.tags (prog.fnStatics fn.name ++ prog.globalEnv)
    [] { regs := [], mem := m, os := os } (prog.fnStatics fn.name ++ prog.globalEnv) [] m 0
    (Refines.init prog.tags (prog.fnStatics fn.name ++ prog.globalEnv) m os)
    (fn.params.zip (args.take fn.params.length)) (by simpa [htake] using hvt)
  have hco' : Sem.coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some args := by
    rw [hnonvar]; exact hco
  refine WPTerm.of_call_internal hdet hfn hco' hwit (fun base callEnv callBlks m' hpush => ?_)
  have hpush' : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
      (prog.fnStatics fn.name ++ prog.globalEnv) [] = some (callEnv, callBlks, m') := by
    rwa [htake] at hpush
  obtain ⟨cur', hr'⟩ := Refines.of_pushCallParams
    (Refines.init prog.tags (prog.fnStatics fn.name ++ prog.globalEnv) m os) hvt hpush'
  have hr'' : Refines prog.tags (prog.fnStatics fn.name ++ prog.globalEnv) cur' []
      { regs := (fn.params.zip args).reverse.map (fun (p, v) => (p.name, v, p.ty)), mem := m, os := os }
      callEnv callBlks m' := by
    simpa [list_map_param_pair_eq] using hr'
  have hvc_body := hvc m os args hvt hlen hpre
  have hkFrame := ContOK.callFrame (prog := prog) (cfg := cfg) (ext := ext)
    (baseEnv := prog.fnStatics fn.name ++ prog.globalEnv) (Q := Q) (fn := fn)
    (m0 := m) (os0 := os) (args := args) (post := post)
    (hpost_ext m os args) hret_ty env blks fs ctx k hcont
  have hres := vcStmt_sound (specs := specs) hkFrame hr'' hvc_body
  rwa [herase] at hres

def CallSpec.of_vcFn {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext}
    (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (hnonvar : fn.variadic = false)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hparams_sc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (herase : annBody.erase = fn.body)
    (hvc : vcFn prog cfg specs fn annBody pre post)
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock → (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      pre m_clean os args → pre m os args)
    (hpost_stack : ∀ {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState},
      post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧ ∀ b blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk)
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val}
      (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock → (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      post m os args rv m_after os' → post m_clean os args rv (dropBlks m_after bs) os')
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os',
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os') :
    CallSpec prog cfg ext where
  sym := fn.name
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  pre := pre
  post := post
  pre_mono := hpre_mono
  post_stack := hpost_stack
  post_drop := fun bs hle habs _ hagree hp => hpost_drop bs hle habs hagree hp
  sound := fun hdet _ hco hpre hcont =>
    vcFn_call_sound hfn hnonvar hret_ty hparams_sc herase hvc hpost_ext hdet hco hpre hcont

def callEntryState (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState)
    (fnName : String) (args : List Val) : Option RunState := do
  let (retTy, paramTys, variadic) ← prog.fnProtos fnName
  let fnTy := CTy.fnPtr retTy paramTys variadic
  match args.reverse with
  | [] =>
    return .running (.expr (.ret (.rval (.fnPtr fnName) fnTy) [.callFnF []]) .returnVal [])
      gEnv [] m os (.stop retTy)
  | last :: revInit =>
    let done := revInit.reverse.map (·, .void)
    return .running (.expr (.ret (.rval last .void) [.callArgF fnName fnTy done []]) .returnVal [])
      gEnv [] m os (.stop retTy)

theorem vcFn_callState {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {gEnv : Env}
    {fn : FnDef} {annBody : AnnStmt}
    {pre : Mem → OSState → List Val → Prop}
    {post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hfn : prog.fns fn.name = some fn)
    (hproto : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), fn.variadic))
    (hnonvar : fn.variadic = false)
    (hret_ty : fn.retTy.isVoid = false)
    (hparams_sc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (herase : annBody.erase = fn.body)
    (hvc : vcFn prog cfg specs fn annBody pre post)
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os',
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpost_sc : ∀ m0 os0 args rv m' os', post m0 os0 args rv m' os' → ValScalarTyped fn.retTy rv)
    {m : Mem} {os : OSState} {args : List Val} {s0 : RunState}
    (hcall : callEntryState prog gEnv m os fn.name args = some s0)
    (hlen : args.length = fn.params.length)
    (hvt : ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2)
    (hpre : pre m os args) :
    WPTerm prog cfg ext (fun rv m' os' => post m os args rv m' os') s0 := by
  unfold callEntryState at hcall
  simp only [hproto, bind, Option.bind, pure, Pure.pure] at hcall
  have hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) false (args.map (·, .void)) = some args :=
    coerceCallArgs_of_valScalarTyped hlen hvt
  have hret_or : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void) :=
    .inl hret_ty
  cases hrev : args.reverse with
  | nil =>
    simp only [hrev] at hcall
    cases hcall
    have hargs_nil : args = [] := by
      have h := congrArg List.reverse hrev
      simpa using h
    subst hargs_nil
    have hdet : Sem.stepDet prog cfg
        (.running (.expr (.ret (.rval (.fnPtr fn.name) (.fnPtr fn.retTy (fn.params.map (·.ty)) fn.variadic))
          [.callFnF []]) .returnVal []) gEnv [] m os (.stop fn.retTy)) =
        some (.callFn fn.name (.fnPtr fn.retTy (fn.params.map (·.ty)) fn.variadic) [] []
          .returnVal gEnv [] m os (.stop fn.retTy)) := rfl
    refine vcFn_call_sound hfn hnonvar hret_or hparams_sc herase hvc hpost_ext hdet hco hpre ?_
    intro rv m' os' hpost
    have hcast := (hpost_sc m os [] rv m' os' hpost).castVal_self m'
    have hret_step : Sem.stepDet prog cfg
        (.running (.expr (.ret (.rval rv fn.retTy) []) .returnVal []) gEnv [] m' os' (.stop fn.retTy)) =
        some (.next (.returned rv (m'.freeStack []) os')) := by
      cases rv <;> (
        unfold Sem.stepDet Sem.unwindReturn Sem.Cont.topRetTy
        dsimp only [Option.bind]
        simp only [hret_ty, Bool.false_eq_true, ↓reduceIte]
        rw [hcast]; rfl)
    have hpost_free := hpost_ext m os [] rv m' (m'.freeStack []) os'
      (by rw [freeStack_nextBlock]; exact Nat.le_refl _)
      (fun b => freeStack_blocks_not_mem m' [] (by simp))
      hpost
    exact WPTerm.of_det hret_step (.returned hpost_free)
  | cons last revInit =>
    simp only [hrev] at hcall
    cases hcall
    have hargs_eq : revInit.reverse ++ [last] = args :=
      (by simpa using congrArg List.reverse hrev : args = revInit.reverse ++ [last]).symm
    have hargVals : (revInit.reverse.map (·, CTy.void)) ++ [(last, CTy.void)] = args.map (·, CTy.void) := by
      rw [← hargs_eq, List.map_append]; rfl
    have hdet : Sem.stepDet prog cfg
        (.running (.expr (.ret (.rval last .void)
          [.callArgF fn.name (.fnPtr fn.retTy (fn.params.map (·.ty)) fn.variadic)
            (revInit.reverse.map (·, .void)) []]) .returnVal []) gEnv [] m os (.stop fn.retTy)) =
        some (.callFn fn.name (.fnPtr fn.retTy (fn.params.map (·.ty)) fn.variadic)
          ((revInit.reverse.map (·, CTy.void)) ++ [(last, CTy.void)]) []
          .returnVal gEnv [] m os (.stop fn.retTy)) := by
      cases last <;> rfl
    rw [hargVals] at hdet
    refine vcFn_call_sound hfn hnonvar hret_or hparams_sc herase hvc hpost_ext hdet hco hpre ?_
    intro rv m' os' hpost
    have hcast := (hpost_sc m os args rv m' os' hpost).castVal_self m'
    have hret_step : Sem.stepDet prog cfg
        (.running (.expr (.ret (.rval rv fn.retTy) []) .returnVal []) gEnv [] m' os' (.stop fn.retTy)) =
        some (.next (.returned rv (m'.freeStack []) os')) := by
      cases rv <;> (
        unfold Sem.stepDet Sem.unwindReturn Sem.Cont.topRetTy
        dsimp only [Option.bind]
        simp only [hret_ty, Bool.false_eq_true, ↓reduceIte]
        rw [hcast]; rfl)
    have hpost_free := hpost_ext m os args rv m' (m'.freeStack []) os'
      (by rw [freeStack_nextBlock]; exact Nat.le_refl _)
      (fun b => freeStack_blocks_not_mem m' [] (by simp))
      hpost
    exact WPTerm.of_det hret_step (.returned hpost_free)

end C99.Proof.VCGen

