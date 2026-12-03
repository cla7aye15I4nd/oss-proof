import C99.Proof.WP

/-!
# Global Environment Bindings

Facts about the global environment assembled by `Sem.initProg`. These lemmas let
proofs project bindings from an initialized program without unfolding variable
initializers or inspecting their payloads.
-/

namespace C99.Proof

open C99 Machine C99.Sem

theorem initWrite_of_withinBound {ok : Bool} {write : Unit → Option α} {result : α}
    (h : withinInitBound ok write = some result) : write () = some result := by
  cases ok <;> simp_all [withinInitBound]

/-- A successful checked allocation leaves every previously allocated block intact. -/
theorem allocChecked_preserves_block {m m' : Mem} {sz al : Nat} {perm : Perm}
    {kind : AllocKind} {ba : UInt64} {init : Nat → MemByte} {bid b : BlockId}
    {blk : Block} (hblk : m.blocks b = some blk)
    (halloc : allocChecked m sz al perm kind ba init = some (bid, m')) :
    m'.blocks b = some blk := by
  have hlt : b < m.nextBlock := by
    cases Nat.lt_or_ge b m.nextBlock with
    | inl h => exact h
    | inr hge =>
        have hnone := m.fresh b hge
        rw [hblk] at hnone
        cases hnone
  unfold allocChecked at halloc
  split at halloc
  · next hsz =>
      split at halloc
      · next hal =>
          split at halloc
          · next hba =>
              simp only [Option.some.injEq] at halloc
              rcases halloc with ⟨rfl, rfl⟩
              change (m.alloc sz al perm kind ba init hsz hal hba).2.blocks b = some blk
              simp [Mem.alloc, Nat.ne_of_lt hlt, hblk]
          · cases halloc
      · cases halloc
  · cases halloc

/-- A checked allocation always returns the old next-block identifier. -/
theorem allocChecked_bid_eq_nextBlock {m m' : Mem} {sz al : Nat} {perm : Perm}
    {kind : AllocKind} {ba : UInt64} {init : Nat → MemByte} {bid : BlockId}
    (halloc : allocChecked m sz al perm kind ba init = some (bid, m')) :
    bid = m.nextBlock := by
  unfold allocChecked at halloc
  split at halloc
  · next hsz =>
      split at halloc
      · next hal =>
          split at halloc
          · next hba =>
              cases halloc
              rfl
          · cases halloc
      · cases halloc
  · cases halloc

/-- Constant-expression evaluation preserves every block allocated before evaluation. -/
theorem evalConstExpr_preserves_block {prog : Prog} {env : Env} {m m' : Mem}
    {strBase : Nat → UInt64} {ns ns' : Nat} {e : CExpr} {v : Val} {ty : CTy}
    {b : BlockId} {blk : Block}
    (heval : evalConstExpr prog env m strBase ns e = some (v, ty, m', ns'))
    (hblk : m.blocks b = some blk) : m'.blocks b = some blk := by
  match e with
  | .lit .. =>
      simp only [evalConstExpr, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heval
      exact hblk
  | .strLit s =>
      simp only [evalConstExpr, bind, Option.bind, pure, Pure.pure] at heval
      split at heval
      · cases heval
      · next pair halloc =>
          rcases pair with ⟨bid, m1⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heval
          exact allocChecked_preserves_block hblk halloc
  | .var x =>
      simp only [evalConstExpr] at heval
      split at heval <;> try split at heval <;> try split at heval <;> try split at heval
      all_goals
        first
        | (cases heval; exact hblk)
        | (cases hproto : prog.fnProtos x <;> simp [hproto] at heval <;>
            rcases heval with ⟨_, _, rfl, rfl⟩ <;> exact hblk)
  | .sizeOfTy t =>
      simp only [evalConstExpr, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heval
      exact hblk
  | .sizeOfExpr e =>
      simp only [evalConstExpr] at heval
      cases ht : exprType? prog.tags env prog.fnProtos e with
      | none => simp [ht] at heval
      | some ty =>
          simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heval
          exact hblk
  | .offsetOf ty path =>
      simp only [evalConstExpr] at heval
      cases hm : memberPath? prog.tags ty path with
      | none => simp [hm] at heval
      | some p =>
          simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heval
          exact hblk
  | .unary op e =>
      simp only [evalConstExpr, bind, Option.bind, pure, Pure.pure] at heval
      split at heval
      · cases heval
      · next res hinner =>
          rcases res with ⟨v1, ty1, m1, ns1⟩
          dsimp at heval
          split at heval
          · cases heval
          · next out hUnary =>
              simp only [Option.some.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl, rfl, rfl⟩ := heval
              exact evalConstExpr_preserves_block hinner hblk
  | .binary op l r =>
      simp only [evalConstExpr, bind, Option.bind, pure, Pure.pure] at heval
      split at heval
      · cases heval
      · next resL hleft =>
          rcases resL with ⟨v1, ty1, m1, ns1⟩
          dsimp at heval
          split at heval
          · cases heval
          · next resR hright =>
              rcases resR with ⟨v2, ty2, m2, ns2⟩
              dsimp at heval
              split at heval
              · cases heval
              · next out hbin =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at heval
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := heval
                  exact evalConstExpr_preserves_block hright (evalConstExpr_preserves_block hleft hblk)
  | .cast t e =>
      simp only [evalConstExpr, bind, Option.bind, pure, Pure.pure] at heval
      split at heval
      · cases heval
      · next res hinner =>
          rcases res with ⟨v1, ty1, m1, ns1⟩
          dsimp at heval
          split at heval
          · cases heval
          · next out hcast =>
              simp only [Option.some.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl, rfl, rfl⟩ := heval
              exact evalConstExpr_preserves_block hinner hblk
  | .paren e => exact evalConstExpr_preserves_block (by simpa [evalConstExpr] using heval) hblk
  | .addrOf e =>
      cases e <;> simp [evalConstExpr] at heval
      rcases heval with ⟨a, t, _, _, _, hm, hns⟩
      cases hm; cases hns; exact hblk
  | .logAnd _ _ | .logOr _ _ | .cond _ _ _ | .comma _ _
  | .deref _ | .index _ _ | .member _ _ | .arrow _ _ | .assign _ _ _ | .incDec _ _
  | .call _ _ | .vaStart _ _ | .vaEnd _ | .vaArg _ _ | .compoundLit _ _ | .stmtExpr _
  | .blockE _ _ | .ifE _ _ _ | .typesCompat _ _ | .asmE _ _ _ _ | .fltLit _ | .bytesLit _ =>
      simp [evalConstExpr] at heval

/-! ## Initializer memory frames -/

theorem writeInitVal_preserves_block {prog : Prog} {env : Env} {m m' : Mem}
    {strBase : Nat → UInt64} {bid b : BlockId} {off : Int64} {ty : CTy}
    {iv : InitVal} {ns ns' : Nat} {blk : Block}
    (hne : b ≠ bid) (hblk : m.blocks b = some blk)
    (hwrite : writeInitVal prog env m strBase bid off ty iv ns = some (m', ns')) :
    m'.blocks b = some blk := by
  let P1 : Mem → Int64 → CTy → Nat → List InitVal → Nat → Prop := fun m off elem idx xs ns =>
    ∀ m' ns', writeInitList prog env m strBase bid off elem idx xs ns = some (m', ns') →
      m.blocks b = some blk → m'.blocks b = some blk
  let P2 : Mem → Int64 → CTy → InitVal → Nat → Prop := fun m off ty iv ns =>
    ∀ m' ns', writeInitVal prog env m strBase bid off ty iv ns = some (m', ns') →
      m.blocks b = some blk → m'.blocks b = some blk
  let P3 : Mem → Nat → Nat → List (String × CTy) → List InitVal → Nat → Nat → Prop := fun m base offAcc flds xs ns bit =>
    ∀ m' ns', writeInitFields prog env m strBase bid base offAcc flds xs ns bit = some (m', ns') →
      m.blocks b = some blk → m'.blocks b = some blk
  have hP : P2 m off ty iv ns := by
    apply writeInitVal.induct prog P1 P2 P3
    · intro m0 off0 ty0 ns0 s elem len hty out nsOut hwrite hblk0
      rw [writeInitVal.eq_1 prog env m0 strBase bid off0 ty0 ns0 s len elem hty] at hwrite
      replace hwrite := initWrite_of_withinBound hwrite
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hwrite
      rcases hwrite with ⟨w, hwr, hw, hns⟩
      subst w
      rw [writeBytes_blocks_ne hwr hne, hblk0]
    · intro m0 off0 ty0 ns0 bs elem len hty out nsOut hwrite hblk0
      rw [writeInitVal.eq_2 prog env m0 strBase bid off0 ty0 ns0 bs len elem hty] at hwrite
      replace hwrite := initWrite_of_withinBound hwrite
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hwrite
      rcases hwrite with ⟨w, hwr, hw, hns⟩
      subst w
      rw [writeBytes_blocks_ne hwr hne, hblk0]
    · intro m0 off0 ty0 ns0 e hnotStr hnotBytes out nsOut hwrite hblk0
      rw [writeInitVal.eq_3 prog env m0 strBase bid off0 ty0 ns0 e hnotStr hnotBytes] at hwrite
      simp only [bind, Option.bind] at hwrite
      split at hwrite
      · cases hwrite
      · next res heval =>
          rcases res with ⟨v, vty, m1, ns1⟩
          dsimp at hwrite
          have hm1 := evalConstExpr_preserves_block heval hblk0
          cases hval : writeVal m1 bid off0 ty0.stripConst v with
          | none => simp [hval] at hwrite
          | some m2 =>
              simp [hval] at hwrite
              rcases hwrite with ⟨rfl, rfl⟩
              rw [writeVal_blocks_ne hval hne, hm1]
    · intro m0 off0 ty0 ns0 xs el len hty hrec out nsOut hwrite hblk0
      rw [writeInitVal.eq_4 prog env m0 strBase bid off0 ty0 ns0 xs el len hty] at hwrite
      replace hwrite := initWrite_of_withinBound hwrite
      exact hrec out nsOut hwrite hblk0
    · intro m0 off0 ty0 ns0 xs flds hty hrec out nsOut hwrite hblk0
      rw [writeInitVal.eq_5 prog env m0 strBase bid off0 ty0 ns0 xs flds hty] at hwrite
      exact hrec out nsOut hwrite hblk0
    · intro m0 off0 ty0 ns0 xs tag hty flds al hlookup hfields out nsOut hwrite hblk0
      rw [writeInitVal.eq_6 prog env m0 strBase bid off0 ty0 ns0 xs tag hty] at hwrite
      rw [hlookup] at hwrite
      exact hfields out nsOut hwrite hblk0
    · intro m0 off0 ty0 ns0 xs tag hty hnot out nsOut hwrite hblk0
      rw [writeInitVal.eq_6 prog env m0 strBase bid off0 ty0 ns0 xs tag hty] at hwrite
      cases hlook : prog.tags.lookup tag with
      | none => simp [hlook] at hwrite
      | some defn =>
          cases defn with
          | structDef flds al => exact False.elim (hnot flds al hlook)
          | unionDef flds _ => simp [hlook] at hwrite
          | enumDef _ => simp [hlook] at hwrite
    · intro m0 off0 ty0 ns0 x tail fst fty rest hty hchild out nsOut hwrite hblk0
      rw [writeInitVal.eq_7 prog env m0 strBase bid off0 ty0 ns0 x tail fty fst rest hty] at hwrite
      exact hchild out nsOut hwrite hblk0
    · intro m0 off0 ty0 ns0 flds hty out nsOut hwrite hblk0
      rw [writeInitVal.eq_8 prog env m0 strBase bid off0 ty0 ns0 flds hty] at hwrite
      simp only [Option.some.injEq, Prod.mk.injEq] at hwrite
      rcases hwrite with ⟨rfl, rfl⟩
      exact hblk0
    · intro m0 off0 ty0 ns0 x tail tag hty fst fty rest al hlookup hchild out nsOut hwrite hblk0
      rw [writeInitVal.eq_9 prog env m0 strBase bid off0 ty0 ns0 x tail tag hty] at hwrite
      rw [hlookup] at hwrite
      exact hchild out nsOut hwrite hblk0
    · intro m0 off0 ty0 ns0 x tail tag hty hnot out nsOut hwrite hblk0
      rw [writeInitVal.eq_9 prog env m0 strBase bid off0 ty0 ns0 x tail tag hty] at hwrite
      cases hlook : prog.tags.lookup tag with
      | none => simp [hlook] at hwrite
      | some defn =>
          cases defn with
          | unionDef flds al => cases flds with
            | nil => simp [hlook] at hwrite
            | cons head rest => rcases head with ⟨fst, fty⟩; exact False.elim (hnot fst fty rest al hlook)
          | structDef flds _ => simp [hlook] at hwrite
          | enumDef _ => simp [hlook] at hwrite
    · intro m0 off0 ty0 ns0 tag hty out nsOut hwrite hblk0
      rw [writeInitVal.eq_10 prog env m0 strBase bid off0 ty0 ns0 tag hty] at hwrite
      simp only [Option.some.injEq, Prod.mk.injEq] at hwrite
      rcases hwrite with ⟨rfl, rfl⟩
      exact hblk0
    · intro m0 off0 ty0 ns0 radix vals elem len hty k hk out nsOut hwrite hblk0
      rw [writeInitVal.eq_11 prog env m0 strBase bid off0 ty0 ns0 radix vals elem len hty] at hwrite
      simp only [hk] at hwrite
      replace hwrite := initWrite_of_withinBound hwrite
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hwrite
      rcases hwrite with ⟨w, hwr, hw, hns⟩
      subst w
      rw [writeBytes_blocks_ne hwr hne, hblk0]
    · intro m0 off0 ty0 ns0 radix vals elem len hty hk out nsOut hwrite hblk0
      rw [writeInitVal.eq_11 prog env m0 strBase bid off0 ty0 ns0 radix vals elem len hty] at hwrite
      rw [hk] at hwrite
      cases hwrite
    · intro iv0 m0 off0 ty0 ns0 hnExpr hnStr hnBytes hnArr hnAnonStruct hnStruct hnAnonUnionHead hnAnonUnionEmpty hnUnionHead hnUnionEmpty hnIntSeq out nsOut hwrite hblk0
      rw [writeInitVal.eq_12 prog env m0 strBase bid off0 ty0 ns0 iv0 hnExpr hnStr hnBytes hnArr hnAnonStruct hnStruct hnAnonUnionHead hnAnonUnionEmpty hnUnionHead hnUnionEmpty hnIntSeq] at hwrite
      cases hwrite
    · intro m0 off0 elem idx ns out nsOut hwrite hblk0
      rw [writeInitList.eq_1 prog env m0 strBase bid off0 elem idx ns] at hwrite
      simp only [Option.some.injEq, Prod.mk.injEq] at hwrite
      rcases hwrite with ⟨rfl, rfl⟩
      exact hblk0
    · intro m0 off0 elem idx iv0 rest ns esz hchild htail out nsOut hwrite hblk0
      rw [writeInitList.eq_2 prog env m0 strBase bid off0 elem idx ns iv0 rest] at hwrite
      simp only [bind, Option.bind] at hwrite
      split at hwrite
      · cases hwrite
      · next pair hfirst =>
          rcases pair with ⟨m1, ns1⟩
          dsimp at hwrite
          have hblk1 := hchild m1 ns1 hfirst hblk0
          exact htail m1 ns1 out nsOut hwrite hblk1
    · intro m0 base offAcc fields ns bit out nsOut hwrite hblk0
      rw [writeInitFields.eq_1 prog env m0 strBase bid base offAcc fields ns bit] at hwrite
      simp only [Option.some.injEq, Prod.mk.injEq] at hwrite
      rcases hwrite with ⟨rfl, rfl⟩
      exact hblk0
    · intro m0 base offAcc fields iv0 rest ns bit hchild htail out nsOut hwrite hblk0
      rw [writeInitFields.eq_2 prog env m0 strBase bid base offAcc fields ns bit iv0 rest] at hwrite
      simp only [bind, Option.bind] at hwrite
      split at hwrite
      · cases hwrite
      · next mem hnext =>
          rcases mem with ⟨off1, ty1, nextByte, nextBit, fieldsRest⟩
          dsimp at hwrite
          split at hwrite
          · cases hwrite
          · next pair hwriteChild =>
              rcases pair with ⟨m1, ns1⟩
              dsimp at hwrite
              have hblk1 := hchild off1 ty1 m1 ns1 hwriteChild hblk0
              exact htail nextByte nextBit fieldsRest m1 ns1 out nsOut hwrite hblk1

  exact hP m' ns' hwrite hblk

/-- Initializing a variable leaves every block that was already present in memory intact. -/
theorem allocVarInit_preserves_block {prog : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns : Nat} {d : VarDecl}
    {bid : BlockId} {ty : CTy} {ns' : Nat} {b : BlockId} {blk : Block}
    (hblk : m.blocks b = some blk)
    (hinit : allocVarInit prog env m base strBase idx ns d = some (bid, ty, m', ns')) :
    m'.blocks b = some blk := by
  rw [allocVarInit.eq_1] at hinit
  simp only [bind, Option.bind] at hinit
  split at hinit
  · cases hinit
  · next pair halloc =>
      rcases pair with ⟨bid0, m1⟩
      have hne : b ≠ bid0 := by
        intro hb
        have hlt := lt_nextBlock_of_some hblk
        rw [hb, allocChecked_bid_eq_nextBlock halloc] at hlt
        exact Nat.lt_irrefl _ hlt
      have hblk1 := allocChecked_preserves_block hblk halloc
      cases hi : d.init? with
      | none =>
          simp only [hi] at hinit
          rcases hinit with ⟨rfl, rfl, rfl, rfl⟩
          by_cases hro : (resolveDeclTy d.ty none).isReadOnly = true <;>
            simp [hro, hne, hblk1]
      | some iv =>
          simp only [hi] at hinit
          split at hinit
          · cases hinit
          · next res hwrite =>
              rcases res with ⟨m2, ns1⟩
              dsimp at hinit
              have hblk2 := writeInitVal_preserves_block hne hblk1 hwrite
              simp only [Option.some.injEq, Prod.mk.injEq] at hinit
              rcases hinit with ⟨rfl, rfl, rfl, rfl⟩
              by_cases hro : (resolveDeclTy d.ty (some iv)).isReadOnly = true <;>
                simp [hro, hne, hblk2]

/-- Global initialization preserves any block that was present before its remaining
declarations were processed. -/
theorem initGlobs_preserves_block {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {b : BlockId} {blk : Block}
    (hblk : m.blocks b = some blk)
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    m'.blocks b = some blk := by
  induction items generalizing idx ns env env' m m' ns' with
  | nil =>
      simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
      rcases hinit with ⟨rfl, rfl, rfl⟩
      exact hblk
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      unfold initProg.initGlobs at hinit
      simp only [bind, Option.bind] at hinit
      split at hinit
      · exact ih hblk hinit
      · split at hinit
        · cases hinit
        · next result halloc =>
            rcases result with ⟨bid, ty, m1, ns1⟩
            change initProg.initGlobs base strBase prog (idx + 1) ns1
              ((d.name, bid, ty) :: env) m1 rest = some (env', m', ns') at hinit
            have hblk1 := allocVarInit_preserves_block hblk halloc
            exact ih hblk1 hinit

/-- Internal traversal: `hsubset` relates the remaining declarations to the source list, so
per-declaration initializer facts can be stated using membership in that source list. -/
private theorem initGlobs_binding_property_aux {prog : Prog} {base strBase : Nat → UInt64}
    {root items : List (Linkage × VarDecl)} {idx ns : Nat} {env env' : Env}
    {m m' : Mem} {ns' : Nat} {name : String}
    (P : BlockId → CTy → Mem → Prop)
    (hsubset : ∀ item ∈ items, item ∈ root)
    (hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ root → d.name = name →
      allocVarInit prog e mem base strBase i n d = some (bid, ty, mm, nn) → P bid ty mm)
    (hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ root → P bid ty mem →
      allocVarInit prog e mem base strBase i n d = some (newBid, newTy, mm, nn) → P bid ty mm)
    (hin : ∀ {bid : BlockId} {ty : CTy}, env.lookup name = some (bid, ty) → P bid ty m)
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    ∀ {bid : BlockId} {ty : CTy}, env'.lookup name = some (bid, ty) → P bid ty m' := by
  intro bid ty hfinal
  induction items generalizing idx ns env env' m m' ns' bid ty with
  | nil =>
      simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
      rcases hinit with ⟨rfl, rfl, rfl⟩
      exact hin hfinal
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      have hitem := hsubset (link, d) (by simp)
      have htail : ∀ item ∈ rest, item ∈ root := by
        intro item hmem
        exact hsubset item (by simp [hmem])
      unfold initProg.initGlobs at hinit
      by_cases hskip : (env.lookup d.name).isSome = true
      · simp only [hskip, ↓reduceIte] at hinit
        exact ih htail hin hinit hfinal
      · simp only [hskip, bind, Option.bind] at hinit
        cases ha : allocVarInit prog env m base strBase idx ns d with
        | none => simp [ha] at hinit
        | some out =>
            rcases out with ⟨bid, ty, mm, nn⟩
            simp only [ha] at hinit
            have halloc : allocVarInit prog env m base strBase idx ns d =
                some (bid, ty, mm, nn) := ha
            have hin' : ∀ {b : BlockId} {t : CTy},
                ((d.name, bid, ty) :: env).lookup name = some (b, t) → P b t mm := by
              intro b t hlookup
              by_cases heq : d.name = name
              · have hbt : b = bid ∧ t = ty := by
                  simpa [List.lookup, heq] using hlookup.symm
                rcases hbt with ⟨rfl, rfl⟩
                exact hnew hitem heq halloc
              · have hlookup' : env.lookup name = some (b, t) := by
                  have hneq : name ≠ d.name := by
                    intro heq'
                    exact heq heq'.symm
                  simpa only [List.lookup, beq_false_of_ne hneq] using hlookup
                exact hkeep hitem (hin hlookup') halloc
            exact ih htail hin' hinit hfinal

/-- A property attached to an already-bound global survives later global initialization.
The callbacks receive membership in the original declaration list, so they can identify the
actual initializer being allocated. -/
theorem initGlobs_binding_property {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {name : String}
    (P : BlockId → CTy → Mem → Prop)
    (hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ items → d.name = name →
      allocVarInit prog e mem base strBase i n d = some (bid, ty, mm, nn) → P bid ty mm)
    (hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ items → P bid ty mem →
      allocVarInit prog e mem base strBase i n d = some (newBid, newTy, mm, nn) → P bid ty mm)
    (hin : ∀ {bid : BlockId} {ty : CTy}, env.lookup name = some (bid, ty) → P bid ty m)
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    ∀ {bid : BlockId} {ty : CTy}, env'.lookup name = some (bid, ty) → P bid ty m' := by
  exact initGlobs_binding_property_aux P (by intro item hmem; exact hmem)
    hnew hkeep hin hinit

/-- `initGlobs` keeps an environment binding that was present before processing its
remaining declarations. A declaration with the same name is skipped. -/
theorem initGlobs_preserves_lookup {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {name : String} {entry : BlockId × CTy}
    (hlookup : env.lookup name = some entry)
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    env'.lookup name = some entry := by
  induction items generalizing idx ns env m env' m' ns' with
  | nil =>
      simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
      obtain ⟨rfl, rfl, rfl⟩ := hinit
      exact hlookup
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      unfold initProg.initGlobs at hinit
      simp only [bind, Option.bind] at hinit
      split at hinit
      · exact ih hlookup hinit
      · next hnot =>
          split at hinit
          · cases hinit
          · next a ha =>
              rcases a with ⟨bid, ty, m1, ns1⟩
              change initProg.initGlobs base strBase prog (idx + 1) ns1
                ((d.name, bid, ty) :: env) m1 rest = some (env', m', ns') at hinit
              have hne : d.name ≠ name := by
                intro heq
                rw [heq, hlookup] at hnot
                simp at hnot
              have hlookup' : ((d.name, bid, ty) :: env).lookup name = some entry := by
                simp only [List.lookup, beq_false_of_ne hne.symm, hlookup]
              exact ih hlookup' hinit

/- A name absent from all declarations remains unbound after `initGlobs`. -/
theorem initGlobs_lookup_none_of_not_mem {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {name : String}
    (hlookup : env.lookup name = none)
    (hmem : name ∉ items.map (fun item => item.2.name))
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    env'.lookup name = none := by
  induction items generalizing idx ns env m env' m' ns' with
  | nil =>
      simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
      obtain ⟨rfl, rfl, rfl⟩ := hinit
      exact hlookup
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hmem
      unfold initProg.initGlobs at hinit
      simp only [bind, Option.bind] at hinit
      split at hinit
      · exact ih hlookup hmem.2 hinit
      · split at hinit
        · cases hinit
        · next result halloc =>
            rcases result with ⟨bid, ty, m1, ns1⟩
            change initProg.initGlobs base strBase prog (idx + 1) ns1
              ((d.name, bid, ty) :: env) m1 rest = some (env', m', ns') at hinit
            have hne : d.name ≠ name := fun heq => hmem.1 heq.symm
            have hlookup' : ((d.name, bid, ty) :: env).lookup name = none := by
              simp only [List.lookup, beq_false_of_ne hne.symm, hlookup]
            exact ih hlookup' hmem.2 hinit

/-- A name absent from the program's declared globals remains absent from the
initialized global environment, provided it is not the separately allocated errno. -/
theorem initProg_global_lookup_none_of_not_mem {tus : List TU}
    {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {name : String}
    (hname : name ≠ "errno")
    (hmem : name ∉ (progOfTUs tus).globals.map (fun item => item.2.name))
    (hinit : initProg tus globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0)) :
    gEnv.lookup name = none := by
  unfold initProg at hinit
  simp only [bind, Option.bind] at hinit
  split at hinit
  · cases hinit
  · next errnoAlloc herrno =>
      rcases errnoAlloc with ⟨errnoBid, mErrno⟩
      dsimp only at hinit
      split at hinit
      · cases hinit
      · next globals hglobals =>
          rcases globals with ⟨env1, m1, ns1⟩
          dsimp only at hinit
          split at hinit
          · cases hinit
          · next statics hstatics =>
              simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hinit
              have hlookup : [("errno", errnoBid, CTy.int IntKind.i32)].lookup name = none := by
                simp only [List.lookup, beq_false_of_ne hname]
              exact initGlobs_lookup_none_of_not_mem hlookup hmem hglobals

/-- A name declared somewhere in the input globals is bound after successful
`initGlobs`. Existing bindings are retained, and a newly allocated declaration is
prepended before the remaining declarations are processed. -/
theorem initGlobs_lookup_isSome_of_mem {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {name : String}
    (hmem : name ∈ items.map (fun item => item.2.name))
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    (env'.lookup name).isSome = true := by
  induction items generalizing idx ns env env' m m' ns' with
  | nil => simp at hmem
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      simp only [List.map_cons, List.mem_cons] at hmem
      unfold initProg.initGlobs at hinit
      simp only [bind, Option.bind] at hinit
      split at hinit
      · next hbound =>
          rcases hmem with hhead | htail
          · have hname : name = d.name := hhead
            cases hlook : env.lookup d.name with
            | none => simp [hlook] at hbound
            | some entry =>
                have hkept := initGlobs_preserves_lookup hlook hinit
                simpa [hname] using congrArg Option.isSome hkept
          · exact ih htail hinit
      · next hnot =>
          split at hinit
          · cases hinit
          · next a ha =>
              rcases a with ⟨bid, ty, m1, ns1⟩
              change initProg.initGlobs base strBase prog (idx + 1) ns1
                ((d.name, bid, ty) :: env) m1 rest = some (env', m', ns') at hinit
              rcases hmem with hhead | htail
              · have hname : name = d.name := hhead
                have hnew : ((d.name, bid, ty) :: env).lookup name = some (bid, ty) := by
                  simp [List.lookup, hname]
                have hkept := initGlobs_preserves_lookup hnew hinit
                rw [hkept]
                rfl
              · exact ih htail hinit

/-- If all definitions named `name` have no static locals, `initStatics` records an
empty static environment for that name (assuming the existing accumulator does too). -/
theorem initStatics_lookup_getD_nil {prog : Prog} {base strBase : Nat → UInt64}
    {gEnv : Env} {idx ns : Nat} {m m' : Mem} {acc acc' : List (String × Env)}
    {fns : List FnDef} {name : String}
    (hstat : ∀ f ∈ fns, collectFnStatics f.body = [])
    (hacc : ∀ entry ∈ acc, entry.1 = name → entry.2 = [])
    (hinit : initProg.initStatics base strBase prog gEnv idx ns m acc fns = some (acc', m')) :
    (acc'.lookup name).getD [] = [] := by
  induction fns generalizing idx ns m acc acc' m' with
  | nil =>
      simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at hinit
      obtain ⟨rfl, rfl⟩ := hinit
      exact lookup_getD_nil hacc
  | cons f rest ih =>
      unfold initProg.initStatics at hinit
      rw [hstat f (.head _)] at hinit
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hinit
      exact ih (fun g hg => hstat g (.tail _ hg)) (by
        intro entry heq hname
        rcases List.mem_cons.mp heq with hhead | htail
        · cases hhead
          rfl
        · exact hacc entry htail hname) hinit
where
  lookup_getD_nil {acc : List (String × Env)} {name : String}
      (hacc : ∀ entry ∈ acc, entry.1 = name → entry.2 = []) :
      (acc.lookup name).getD [] = [] := by
    induction acc with
    | nil => rfl
    | cons entry rest ih =>
        rcases entry with ⟨key, value⟩
        by_cases hkey : key = name
        · have hv := hacc (key, value) (.head _) hkey
          change value = [] at hv
          simp [List.lookup, hkey, hv]
        · have hrest : ∀ entry ∈ rest, entry.1 = name → entry.2 = [] :=
            fun e he hn => hacc e (.tail _ he) hn
          have hne : name ≠ key := fun heq => hkey heq.symm
          simp [List.lookup, beq_false_of_ne hne, ih hrest]

/-- A successful `initProg` binds every name declared among the program globals in
its returned global environment. -/
theorem initProg_global_lookup_isSome_of_mem {tus : List TU}
    {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {name : String}
    (hmem : name ∈ (progOfTUs tus).globals.map (fun item => item.2.name))
    (hinit : initProg tus globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0)) :
    (gEnv.lookup name).isSome = true := by
  unfold initProg at hinit
  simp only [bind, Option.bind] at hinit
  split at hinit
  · cases hinit
  · next e herrno =>
      rcases e with ⟨eBid, mE⟩
      dsimp only at hinit
      split at hinit
      · cases hinit
      · next g hglobs =>
          rcases g with ⟨env1, m1, ns1⟩
          dsimp only at hinit
          split at hinit
          · cases hinit
          · next st hstatics =>
              simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hinit
              exact initGlobs_lookup_isSome_of_mem hmem hglobs

end C99.Proof
