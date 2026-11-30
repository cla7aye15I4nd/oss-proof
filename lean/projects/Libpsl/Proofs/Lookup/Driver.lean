import C99.Proof.Hoare
import Libpsl.Proofs.Lookup.Leaves

/-!
# Top-Level Driver Proofs for `Libpsl.Code.src.Lookup` (`lookup_string_in_fixed_set.c`)

Proves `LookupStringInFixedSet_safe` (full memory safety, bounded termination via a
lexicographic outer-loop measure + `keyMeasure` inner-loop measure, and zero stack/heap
leaks via `ROExt`) and exports the combined module theorem `libpslLookupSafe` alongside
`GetUtfMode_safe`.
-/

namespace Libpsl.LookupDriverProof

open C99 C99.Sem C99.Proof C99.Proof.VCGen
open _root_.Spec C99.Policy Libpsl.Code.src.Lookup Libpsl.LookupProof

/-! ## 1. Linked Program Facts & Spec Environment -/

/-- Static/linking facts required on `prog` for `lookup_string_in_fixed_set.c` functions. -/
structure LookupTUProgFacts (prog : Prog) : Prop where
  fn_GetUtfMode : prog.fns "GetUtfMode" = some lookupTU_fn_GetUtfMode
  proto_GetUtfMode : prog.fnProtos "GetUtfMode" =
    some (.int .i32, [.ptr (.const_ (.int .u8)), .typedef "size_t" (.int .u64)], false)
  fn_GetMultibyteLength : prog.fns "GetMultibyteLength" = some lookupTU_fn_GetMultibyteLength
  proto_GetMultibyteLength : prog.fnProtos "GetMultibyteLength" = some (.int .i32, [.int .i8], false)
  stat_multibyteTable : ∀ bt ty, prog.globalEnv.lookup "multibyte_length_table" = some (bt, ty) →
    (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
      some (bt, ty)
  fn_IsMatchUnchecked : prog.fns "IsMatchUnchecked" = some lookupTU_fn_IsMatchUnchecked
  proto_IsMatchUnchecked : prog.fnProtos "IsMatchUnchecked" =
    some (.int .i32, [.const_ (.int .u8), .ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))], false)
  nstat_IMU_ML : (prog.fnStatics "IsMatchUnchecked" ++ prog.globalEnv).lookup "GetMultibyteLength" = none
  enum_ML : Sem.enumConst? prog.tags "GetMultibyteLength" = none
  fn_NextPos : prog.fns "NextPos" = some lookupTU_fn_NextPos
  proto_NextPos : prog.fnProtos "NextPos" =
    some (.void,
      [.ptr (.ptr (.const_ (.int .u8))), .ptr (.ptr (.const_ (.int .i8))), .ptr (.ptr (.const_ (.int .i8)))],
      false)
  nstat_NP_ML : (prog.fnStatics "NextPos" ++ prog.globalEnv).lookup "GetMultibyteLength" = none
  fn_GetNextOffset : prog.fns "GetNextOffset" = some lookupTU_fn_GetNextOffset
  proto_GetNextOffset : prog.fnProtos "GetNextOffset" =
    some (.int .i32,
      [.ptr (.ptr (.const_ (.int .u8))), .ptr (.const_ (.int .u8)), .ptr (.ptr (.const_ (.int .u8)))],
      false)
  fn_IsEOL : prog.fns "IsEOL" = some lookupTU_fn_IsEOL
  proto_IsEOL : prog.fnProtos "IsEOL" =
    some (.int .i32, [.ptr (.const_ (.int .u8)), .ptr (.const_ (.int .u8))], false)
  fn_IsMatch : prog.fns "IsMatch" = some lookupTU_fn_IsMatch
  proto_IsMatch : prog.fnProtos "IsMatch" =
    some (.int .i32,
      [.ptr (.const_ (.int .u8)), .ptr (.const_ (.int .u8)),
       .ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))],
      false)
  nstat_IM_IMU : (prog.fnStatics "IsMatch" ++ prog.globalEnv).lookup "IsMatchUnchecked" = none
  enum_IMU : Sem.enumConst? prog.tags "IsMatchUnchecked" = none
  fn_IsEndCharMatch : prog.fns "IsEndCharMatch" = some lookupTU_fn_IsEndCharMatch
  proto_IsEndCharMatch : prog.fnProtos "IsEndCharMatch" =
    some (.int .i32,
      [.ptr (.const_ (.int .u8)), .ptr (.const_ (.int .u8)),
       .ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))],
      false)
  nstat_IECM_IMU : (prog.fnStatics "IsEndCharMatch" ++ prog.globalEnv).lookup "IsMatchUnchecked" = none
  fn_GetReturnValue : prog.fns "GetReturnValue" = some lookupTU_fn_GetReturnValue
  proto_GetReturnValue : prog.fnProtos "GetReturnValue" =
    some (.int .i32,
      [.ptr (.const_ (.int .u8)), .ptr (.const_ (.int .u8)),
       .ptr (.const_ (.int .i8)), .ptr (.int .i32)],
      false)
  fn_LookupStringInFixedSet : prog.fns "LookupStringInFixedSet" = some lookupTU_fn_LookupStringInFixedSet
  proto_LookupStringInFixedSet : prog.fnProtos "LookupStringInFixedSet" =
    some (.int .i32,
      [.ptr (.const_ (.int .u8)), .typedef "size_t" (.int .u64),
       .ptr (.const_ (.int .i8)), .typedef "size_t" (.int .u64)],
      false)
  nstat_GetNextOffset : (prog.fnStatics "LookupStringInFixedSet" ++ prog.globalEnv).lookup "GetNextOffset" = none
  enum_GetNextOffset : Sem.enumConst? prog.tags "GetNextOffset" = none
  nstat_IsEOL : (prog.fnStatics "LookupStringInFixedSet" ++ prog.globalEnv).lookup "IsEOL" = none
  enum_IsEOL : Sem.enumConst? prog.tags "IsEOL" = none
  nstat_IsMatch : (prog.fnStatics "LookupStringInFixedSet" ++ prog.globalEnv).lookup "IsMatch" = none
  enum_IsMatch : Sem.enumConst? prog.tags "IsMatch" = none
  nstat_NextPos : (prog.fnStatics "LookupStringInFixedSet" ++ prog.globalEnv).lookup "NextPos" = none
  enum_NextPos : Sem.enumConst? prog.tags "NextPos" = none
  nstat_GetReturnValue : (prog.fnStatics "LookupStringInFixedSet" ++ prog.globalEnv).lookup "GetReturnValue" = none
  enum_GetReturnValue : Sem.enumConst? prog.tags "GetReturnValue" = none
  nstat_IsEndCharMatch : (prog.fnStatics "LookupStringInFixedSet" ++ prog.globalEnv).lookup "IsEndCharMatch" = none
  enum_IsEndCharMatch : Sem.enumConst? prog.tags "IsEndCharMatch" = none

/-- `SpecEnv` populated with `GetMultibyteLength` and `IsMatchUnchecked` call specs. -/
def lookupDriverSpecs {prog : Prog} (pf : LookupTUProgFacts prog) (ext : ExtHandler) :
    SpecEnv prog strictC17 ext
  | "GetMultibyteLength" =>
      some (getMultibyteLengthCallSpec prog ext pf.fn_GetMultibyteLength pf.stat_multibyteTable)
  | "IsMatchUnchecked" =>
      some (isMatchUncheckedCallSpec prog ext pf.fn_GetMultibyteLength pf.stat_multibyteTable
        pf.nstat_IMU_ML pf.enum_ML pf.proto_GetMultibyteLength pf.fn_IsMatchUnchecked)
  | _ => none

/-! ## 2. `LocalFrameMem`, `MultibyteTableReady`, and Cell Preservation Helpers -/

private theorem freeStack_nil (m : Mem) : m.freeStack [] = m := by
  cases m; simp [Mem.freeStack]

private theorem localFrameMem_of_kindPreserved {m0 m m' : Mem} {localBlks changed : List BlockId}
    (hf : LocalFrameMem m0 m localBlks)
    (hkp : KindPreserved m m')
    (hle : m.nextBlock ≤ m'.nextBlock)
    (heq : ∀ b, b ∉ changed → m'.blocks b = m.blocks b)
    (hsub : ∀ b ∈ changed, b ∈ localBlks) :
    LocalFrameMem m0 m' localBlks := by
  refine ⟨Nat.le_trans hf.1 hle, ?_, hf.2.2.1, ?_, ?_⟩
  · intro b hb
    have hnot : b ∉ changed := fun hin =>
      Nat.not_lt_of_le (hf.2.2.2.1 b (hsub b hin)).1 hb
    rw [heq b hnot, hf.2.1 b hb]
  · intro b hmem
    obtain ⟨hge, blk, hbm, hk⟩ := hf.2.2.2.1 b hmem
    obtain ⟨blk', hbm', hk'⟩ := hkp b blk hbm
    exact ⟨hge, blk', hbm', hk'.trans hk⟩
  · intro b blk' hge hbm'
    by_cases hch : b ∈ changed
    · obtain ⟨_, blk, hbm, hk⟩ := hf.2.2.2.1 b (hsub b hch)
      obtain ⟨blk'', hbm'', hk''⟩ := hkp b blk hbm
      rw [hbm'] at hbm''
      cases hbm''
      exact Or.inl ⟨hk''.trans hk, hsub b hch⟩
    · rw [heq b hch] at hbm'
      exact hf.2.2.2.2 b blk' hge hbm'

private theorem localFrameMem_of_blocks_eq {m0 m m' : Mem} {localBlks : List BlockId}
    (hf : LocalFrameMem m0 m localBlks)
    (hle : m.nextBlock ≤ m'.nextBlock) (heq : ∀ b, m'.blocks b = m.blocks b) :
    LocalFrameMem m0 m' localBlks :=
  localFrameMem_of_kindPreserved (changed := ([] : List BlockId)) hf (KindPreserved.of_blocks_eq heq)
    hle (fun b _ => heq b) (fun _ (h : _ ∈ ([] : List BlockId)) => False.elim (by cases h))

private theorem localFrameMem_of_writePlace {tags : TypeEnv} {m0 m m' : Mem}
    {localBlks : List BlockId} {cb : BlockId} {off : Int64} {ty : CTy} {r res : ExprRes}
    (hf : LocalFrameMem m0 m localBlks) (hmem : cb ∈ localBlks)
    (hwp : Sem.writePlace tags m cb off ty r = some (res, m')) :
    LocalFrameMem m0 m' localBlks := by
  obtain ⟨_, blk, hbm, _⟩ := hf.2.2.2.1 cb hmem
  obtain ⟨bs, hbs⟩ := writePlace_writeBytes hwp
  exact hf.write_stack hmem hbm hbs

private theorem multibyteTable_of_stack_changes {tags : TypeEnv} {baseEnv : Env}
    {m0 m m' : Mem} {localBlks changed : List BlockId}
    (hf : LocalFrameMem m0 m localBlks)
    (htab : MultibyteTableReady tags m baseEnv)
    (heq : ∀ b, b ∉ changed → m'.blocks b = m.blocks b)
    (hsub : ∀ b ∈ changed, b ∈ localBlks) :
    MultibyteTableReady tags m' baseEnv := by
  rcases htab with ⟨bt, tblk, hlu, hbm, hperm, hkind, hsz, hent⟩
  have hnot : bt ∉ changed := fun hin => by
    obtain ⟨_, sblk, hsbm, hsk⟩ := hf.2.2.2.1 bt (hsub bt hin)
    rw [hbm] at hsbm; cases hsbm
    rw [hkind] at hsk; cases hsk
  have hmeq : m'.blocks bt = some tblk := (heq bt hnot).trans hbm
  refine ⟨bt, tblk, hlu, hmeq, hperm, hkind, hsz, fun idx hi => ?_⟩
  obtain ⟨bv, hrd, hrng⟩ := hent idx hi
  exact ⟨bv, (readVal_of_blocks_eq (heq bt hnot)).symm ▸ hrd, hrng⟩

private theorem multibyteTable_of_blocks_eq {tags : TypeEnv} {baseEnv : Env} {m m' : Mem}
    (htab : MultibyteTableReady tags m baseEnv) (heq : ∀ b, m'.blocks b = m.blocks b) :
    MultibyteTableReady tags m' baseEnv := by
  rcases htab with ⟨bt, tblk, hlu, hbm, hperm, hkind, hsz, hent⟩
  have hmeq : m'.blocks bt = some tblk := (heq bt).trans hbm
  refine ⟨bt, tblk, hlu, hmeq, hperm, hkind, hsz, fun idx hi => ?_⟩
  obtain ⟨bv, hrd, hrng⟩ := hent idx hi
  exact ⟨bv, (readVal_of_blocks_eq (heq bt)).symm ▸ hrd, hrng⟩

private theorem ptrCell_lt_nextBlock {tags : TypeEnv} {m : Mem} {cell : Val} {cb : BlockId}
    {coff : Int64} {ty v : _} (h : PtrCell tags m cell cb coff ty v) : cb < m.nextBlock := by
  rcases h with ⟨_, _, hbm, _⟩; exact lt_nextBlock_of_some hbm

private theorem slicePtr_lt_nextBlock {m : Mem} {b : BlockId} {off0 : Int64} {len : Nat}
    {p : Val} {i : Nat} (h : SlicePtr m b off0 len p i) : b < m.nextBlock := by
  rcases h with ⟨⟨_, hbm, _⟩, _⟩; exact lt_nextBlock_of_some hbm

private theorem localIntSlot_of_blocks_ne {env : Env} {m m' : Mem} {x : String} {ty : CTy}
    {k : IntKind} {v : BitVec k.bits} {b cb : BlockId}
    (hl : env.lookup x = some (b, ty)) (hne : b ≠ cb)
    (heq : ∀ b', b' ≠ cb → m'.blocks b' = m.blocks b')
    (h : LocalIntSlot env m x ty k v) : LocalIntSlot env m' x ty k v := by
  rcases h with ⟨b', blk, hl', hty, hbm, hrw, hsz, hal, hrb⟩
  rw [hl] at hl'; cases hl'
  have heqb := heq b hne
  refine ⟨b, blk, hl, hty, heqb ▸ hbm, hrw, hsz, hal, ?_⟩
  unfold Mem.readBytes at hrb ⊢; rwa [heqb]

/-! ## 3. Generic Hoare Call Bridge, Argument Lists & Slot Combinators -/

private theorem exprList_two {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {e1 e2 : CExpr} {v1 v2 : Val} {t1 t2 : CTy}
    (h1 : ExprSpec prog cfg ext Q env blks m os [] e1
      (fun rv rty m' os' mods' => rv = v1 ∧ rty = t1 ∧ m' = m ∧ os' = os ∧ mods' = []))
    (h2 : ExprSpec prog cfg ext Q env blks m os [] e2
      (fun rv rty m' os' mods' => rv = v2 ∧ rty = t2 ∧ m' = m ∧ os' = os ∧ mods' = [])) :
    ExprListSpec prog cfg ext Q env blks m os [] [] [e1, e2]
      (fun vs m' os' => vs = [(v1, t1), (v2, t2)] ∧ m' = m ∧ os' = os) :=
  ExprListSpec.cons h1 (fun _ _ m1 os1 mods1 ⟨rfl, rfl, hm1, hos1, hmd1⟩ => by
    subst hm1 hos1 hmd1
    exact ExprListSpec.singleton (ExprSpec.mono h2
      (fun _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, _⟩ => ⟨rfl, rfl, rfl⟩)))

private theorem exprList_three {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {e1 e2 e3 : CExpr} {v1 v2 v3 : Val} {t1 t2 t3 : CTy}
    (h1 : ExprSpec prog cfg ext Q env blks m os [] e1
      (fun rv rty m' os' mods' => rv = v1 ∧ rty = t1 ∧ m' = m ∧ os' = os ∧ mods' = []))
    (h2 : ExprSpec prog cfg ext Q env blks m os [] e2
      (fun rv rty m' os' mods' => rv = v2 ∧ rty = t2 ∧ m' = m ∧ os' = os ∧ mods' = []))
    (h3 : ExprSpec prog cfg ext Q env blks m os [] e3
      (fun rv rty m' os' mods' => rv = v3 ∧ rty = t3 ∧ m' = m ∧ os' = os ∧ mods' = [])) :
    ExprListSpec prog cfg ext Q env blks m os [] [] [e1, e2, e3]
      (fun vs m' os' => vs = [(v1, t1), (v2, t2), (v3, t3)] ∧ m' = m ∧ os' = os) :=
  ExprListSpec.cons h1 (fun _ _ m1 os1 mods1 ⟨rfl, rfl, hm1, hos1, hmd1⟩ => by
    subst hm1 hos1 hmd1
    exact ExprListSpec.cons h2 (fun _ _ m2 os2 mods2 ⟨rfl, rfl, hm2, hos2, hmd2⟩ => by
      subst hm2 hos2 hmd2
      exact ExprListSpec.singleton (ExprSpec.mono h3
        (fun _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, _⟩ => ⟨rfl, rfl, rfl⟩))))

private theorem exprList_four {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {e1 e2 e3 e4 : CExpr} {v1 v2 v3 v4 : Val} {t1 t2 t3 t4 : CTy}
    (h1 : ExprSpec prog cfg ext Q env blks m os [] e1
      (fun rv rty m' os' mods' => rv = v1 ∧ rty = t1 ∧ m' = m ∧ os' = os ∧ mods' = []))
    (h2 : ExprSpec prog cfg ext Q env blks m os [] e2
      (fun rv rty m' os' mods' => rv = v2 ∧ rty = t2 ∧ m' = m ∧ os' = os ∧ mods' = []))
    (h3 : ExprSpec prog cfg ext Q env blks m os [] e3
      (fun rv rty m' os' mods' => rv = v3 ∧ rty = t3 ∧ m' = m ∧ os' = os ∧ mods' = []))
    (h4 : ExprSpec prog cfg ext Q env blks m os [] e4
      (fun rv rty m' os' mods' => rv = v4 ∧ rty = t4 ∧ m' = m ∧ os' = os ∧ mods' = [])) :
    ExprListSpec prog cfg ext Q env blks m os [] [] [e1, e2, e3, e4]
      (fun vs m' os' => vs = [(v1, t1), (v2, t2), (v3, t3), (v4, t4)] ∧ m' = m ∧ os' = os) :=
  ExprListSpec.cons h1 (fun _ _ m1 os1 mods1 ⟨rfl, rfl, hm1, hos1, hmd1⟩ => by
    subst hm1 hos1 hmd1
    exact ExprListSpec.cons h2 (fun _ _ m2 os2 mods2 ⟨rfl, rfl, hm2, hos2, hmd2⟩ => by
      subst hm2 hos2 hmd2
      exact ExprListSpec.cons h3 (fun _ _ m3 os3 mods3 ⟨rfl, rfl, hm3, hos3, hmd3⟩ => by
        subst hm3 hos3 hmd3
        exact ExprListSpec.singleton (ExprSpec.mono h4
          (fun _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, _⟩ => ⟨rfl, rfl, rfl⟩)))))

private theorem ExprSpec.call_vcFn {prog : Prog} {ext : ExtHandler}
    {specs : SpecEnv prog strictC17 ext}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {mods : ModSet}
    (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (arg : CExpr) (rest : List CExpr)
    {retTy : CTy} {paramTys : List CTy} {variadic : Bool}
    (hnenv : env.lookup fn.name = none)
    (henum : Sem.enumConst? prog.tags fn.name = none)
    (hproto : prog.fnProtos fn.name = some (retTy, paramTys, variadic))
    (hfn : prog.fns fn.name = some fn)
    (hnonvar : fn.variadic = false)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hparams_sc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (herase : annBody.erase = fn.body)
    (hvc : vcFn prog strictC17 specs fn annBody pre post)
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os',
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    {Pargs : List (Val × CTy) → Mem → OSState → Prop}
    (hargs : ExprListSpec prog strictC17 ext Q env blks m os mods [] (arg :: rest) Pargs)
    {Post : Val → CTy → Mem → OSState → ModSet → Prop}
    (hcall : ∀ vs m2 os2, Pargs vs m2 os2 →
      ∃ args,
        Sem.coerceCallArgs m2 (fn.params.map (·.ty)) false vs = some args ∧
        pre m2 os2 args ∧
        (∀ rv m' os', post m2 os2 args rv m' os' → Post rv fn.retTy m' os' [])) :
    ExprSpec prog strictC17 ext Q env blks m os mods (.call (.var fn.name) (arg :: rest)) Post := by
  refine ExprSpec.call_args
    (Pfn := fun sym' fnTy' m1 os1 mods1 =>
      sym' = fn.name ∧ fnTy' = .fnPtr retTy paramTys variadic ∧ m1 = m ∧ os1 = os ∧ mods1 = mods)
    (Pargs := fun sym' fnTy' vs m2 os2 =>
      sym' = fn.name ∧ fnTy' = .fnPtr retTy paramTys variadic ∧ Pargs vs m2 os2)
    (hfn := ExprSpec.mono (PureExprSpec.var_fnProto hnenv henum hproto).to_expr
      (fun _ _ _ _ _ ⟨⟨hv, hty⟩, hm, hos, hmd⟩ => ⟨fn.name, hv, rfl, hty, hm, hos, hmd⟩))
    (hargs := fun sym' fnTy' m1 os1 mods1 ⟨hsym, hty, hm, hos, hmd⟩ => by
      subst hsym hty hm hos hmd
      exact hargs.mono (fun vs m2 os2 hp => ⟨rfl, rfl, hp⟩)) ?_
  intro sym' fnTy vs m2 os2 fs ctx k ⟨hsym, hty, hpargs⟩ hcont _ hdet
  subst hsym hty
  obtain ⟨args, hco, hpre, hpost⟩ := hcall vs m2 os2 hpargs
  exact VCGen.vcFn_call_sound hfn hnonvar hret_ty hparams_sc herase hvc hpost_ext hdet hco hpre
    (fun rv m' os' hp => hcont rv fn.retTy m' os' (hpost rv m' os' hp))

private theorem ptrCell_readPlace {tags : TypeEnv} {m : Mem} {mods : ModSet}
    {cb : BlockId} {coff : Int64} {ty el : CTy} {v : Val}
    (hty : ty.unqual = .ptr el)
    (hmod : mods.conflicts cb coff (sizeofTy tags ty) = false)
    (hpc : PtrCell tags m (.ptr cb coff) cb coff ty v) :
    Sem.readPlace tags m mods .rval cb coff ty = some (.rval v (.ptr el)) := by
  rcases hpc with ⟨_, blk, _, _, _, _, hrd⟩
  have hdec : ty.decay = .ptr el := cty_decay_eq_ptr ty hty
  unfold Sem.readPlace; dsimp only; rw [hty]
  simp only [hmod, Bool.not_false, guard_true, hrd, Option.map_some, hdec, bind, Option.bind]

private theorem pureExpr_ptrCell_var {prog : Prog} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {x : String} {b : BlockId} {ty el : CTy} {v : Val}
    (hl : env.lookup x = some (b, ty)) (hty : ty.unqual = .ptr el)
    (hpc : PtrCell prog.tags m (.ptr b 0) b 0 ty v) :
    PureExprSpec prog strictC17 ext Q env blks m os [] (.var x)
      (fun rv rty => rv = v ∧ rty = .ptr el) :=
  PureExprSpec.var_readPlace hl (ptrCell_readPlace hty (modSet_conflicts_nil _ _ _) hpc)

private theorem expr_ptrCell_var {prog : Prog} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {x : String} {b : BlockId} {ty el : CTy} {v : Val}
    (hl : env.lookup x = some (b, ty)) (hty : ty.unqual = .ptr el)
    (hpc : PtrCell prog.tags m (.ptr b 0) b 0 ty v) :
    ExprSpec prog strictC17 ext Q env blks m os [] (.var x)
      (fun rv rty m' os' mods' => rv = v ∧ rty = .ptr el ∧ m' = m ∧ os' = os ∧ mods' = []) :=
  ExprSpec.mono (pureExpr_ptrCell_var hl hty hpc).to_expr
    (fun _ _ _ _ _ ⟨⟨hv, hty'⟩, hm, hos, hmd⟩ => ⟨hv, hty', hm, hos, hmd⟩)

private theorem expr_ptrCell_addrOf {prog : Prog} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {x : String} {b : BlockId} {ty : CTy}
    (hl : env.lookup x = some (b, ty)) :
    ExprSpec prog strictC17 ext Q env blks m os [] (.addrOf (.var x))
      (fun rv rty m' os' mods' => rv = .ptr b 0 ∧ rty = .ptr ty ∧ m' = m ∧ os' = os ∧ mods' = []) :=
  ExprSpec.mono (ExprSpec.addrOf (PureLvalSpec.var hl).to_lval)
    (fun _ _ _ _ _ ⟨_, _, _, hv, ht, ⟨⟨rfl, rfl, rfl⟩, hm, hos, hmd⟩⟩ => ⟨hv, ht, hm, hos, hmd⟩)

private theorem ptrCell_eq_cmp_expr {prog : Prog} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {op : BinOp} (hop : op = .eq ∨ op = .ne)
    {x y : String} {bx by_ : BlockId} {tx ty elx ely : CTy}
    {sb : BlockId} {soff0 : Int64} {slen ix iy : Nat}
    (hlx : env.lookup x = some (bx, tx)) (htx : tx.unqual = .ptr elx)
    (hly : env.lookup y = some (by_, ty)) (hty : ty.unqual = .ptr ely)
    (hpcx : PtrCell prog.tags m (.ptr bx 0) bx 0 tx (.ptr sb (Int64.ofInt (soff0.toInt + ix))))
    (hpcy : PtrCell prog.tags m (.ptr by_ 0) by_ 0 ty (.ptr sb (Int64.ofInt (soff0.toInt + iy))))
    (hspx : SlicePtr m sb soff0 slen (.ptr sb (Int64.ofInt (soff0.toInt + ix))) ix)
    (hspy : SlicePtr m sb soff0 slen (.ptr sb (Int64.ofInt (soff0.toInt + iy))) iy) :
    ExprSpec prog strictC17 ext Q env blks m os [] (.binary op (.var x) (.var y))
      (fun rv rty m' os' _ =>
        ∃ b : BitVec IntKind.i32.bits,
          rv = .int .i32 b ∧ rty = .int .i32 ∧ m' = m ∧ os' = os ∧
          Sem.isTruthy rv = some (if op == .eq then decide (ix = iy) else decide (ix ≠ iy))) := by
  let px := Val.ptr sb (Int64.ofInt (soff0.toInt + ix))
  let py := Val.ptr sb (Int64.ofInt (soff0.toInt + iy))
  have hcmp : Sem.evalPtrCmp m op px py =
      some (.int .i32 (if (if op == .eq then ix = iy else ix ≠ iy) then 1 else 0)) := by
    have hbeq := sliceOff_beq_iff hspx.1 hspx.2.1 hspy.2.1
    unfold Sem.evalPtrCmp
    rcases hop with rfl | rfl <;> by_cases heq : ix = iy
    · subst heq; simp [px, py]
    · simp only [px, py, beq_self_eq_true, Bool.true_and, hbeq, decide_eq_false heq,
        ↓reduceIte, Bool.false_eq_true, Option.map_some, Option.some.injEq]
      simp [heq]
    · subst heq; simp [px, py]
    · simp only [px, py, beq_self_eq_true, Bool.true_and, hbeq, decide_eq_false heq,
        Bool.not_false, Option.map_some, Option.some.injEq]
      simp [heq]
    all_goals try decide
  have hbin : PureExprSpec prog strictC17 ext Q env blks m os [] (.binary op (.var x) (.var y))
      (fun res t => res = .int .i32 (if (if op == .eq then ix = iy else ix ≠ iy) then 1 else 0) ∧
        t = .int .i32) :=
    PureExprSpec.binary_ptrCmp
      (hop.elim Or.inl (fun h => Or.inr (Or.inl h)))
      (Or.inl (show (CTy.ptr elx).isPtr = true from rfl))
      (pureExpr_ptrCell_var hlx htx hpcx)
      (pureExpr_ptrCell_var hly hty hpcy)
      hcmp
  refine ExprSpec.mono hbin.to_expr ?_
  rintro rv rty m' os' _ ⟨⟨rfl, rfl⟩, rfl, rfl, _⟩
  refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
  rcases hop with rfl | rfl <;> by_cases heq : ix = iy <;> simp [Sem.isTruthy, heq, IntKind.bits]

private theorem assign_ptrCell_var {prog : Prog} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {x y : String} {bx by_ : BlockId} {el : CTy} {v : Val}
    (hlx : env.lookup x = some (bx, .ptr el)) (hnc : (CTy.ptr el).isConst = false)
    (hly : env.lookup y = some (by_, .ptr el))
    (hpcx : ∃ v0, PtrCell prog.tags m (.ptr bx 0) bx 0 (.ptr el) v0)
    (hpcy : PtrCell prog.tags m (.ptr by_ 0) by_ 0 (.ptr el) v)
    (hvt : ValScalarTyped (.ptr el) v) :
    ExprSpec prog strictC17 ext Q env blks m os [] (.assign .eq (.var x) (.var y))
      (fun resV resTy m' os' _ =>
        resV = v ∧ resTy = .ptr el ∧ os' = os ∧
        ∃ mwr, Sem.writeVal m bx 0 (.ptr el) v = some mwr ∧ m' = mwr ∧
          m'.nextBlock = m.nextBlock ∧ (∀ b, b ≠ bx → m'.blocks b = m.blocks b) ∧
          PtrCell prog.tags m' (.ptr bx 0) bx 0 (.ptr el) v) := by
  obtain ⟨v0, hpcx0⟩ := hpcx
  obtain ⟨mwr, hwr, hnb, hne, hpcx'⟩ := hpcx0.writeVal hnc rfl hvt
  have hwp : Sem.writePlace prog.tags m bx 0 (.ptr el) (.rval v (.ptr el)) =
      some (.rval v (.ptr el), mwr) := by
    unfold Sem.writePlace
    have hcast := hvt.castVal_self m
    simp only [CTy.unqual, hcast, hwr, bind, Option.bind, pure, Pure.pure]
  refine ExprSpec.assign_eq (PureLvalSpec.var hlx).to_lval ?_
  rintro b off lty m1 os1 mods1 ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  refine ExprSpec.mono (expr_ptrCell_var hly rfl hpcy) ?_
  rintro rv rty m2 os2 mods2 ⟨hrv, hrty, hm2, hos2, hmd2⟩
  subst hm2 hos2 hmd2 hrty hrv
  exact ⟨modSet_conflicts_nil _ _ _, rv, mwr, hwp, rfl, rfl, rfl, mwr, hwr, rfl, hnb, hne, hpcx'⟩

private theorem negOne_pureExprSpec {prog : Prog} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {mods : ModSet} :
    PureExprSpec prog strictC17 ext Q env blks m os mods
      (.unary .neg (.lit 1 .i32 .none .dec none))
      (fun rv rty => rv = .int .i32 (BitVec.ofInt IntKind.i32.bits (-1)) ∧ rty = .int .i32) := by
  refine PureExprSpec.unary
    (PureExprSpec.lit prog strictC17 ext Q env blks m os mods 1 .i32 .none .dec none) ?_
  rintro v t ⟨rfl, rfl⟩
  refine ⟨.int .i32 (BitVec.ofInt IntKind.i32.bits (-1)), .int .i32, ?_, rfl, rfl⟩
  rfl

private theorem retNegOne_stmtSpec {prog : Prog} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {PR : Val → List BlockId → Mem → OSState → Prop}
    (hpr : PR (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) blks m os) :
    StmtSpecEx prog strictC17 ext Q env blks m os (.int .i32)
      (.returnStmt (some (.unary .neg (.lit 1 .i32 .none .dec none))))
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False) PR := by
  refine StmtSpecEx.returnStmt_some rfl negOne_pureExprSpec.to_expr ?_
  rintro _ _ m' os' _ ⟨⟨rfl, rfl⟩, rfl, rfl, _⟩
  exact ⟨.int .i32 (BitVec.ofInt IntKind.i32.bits (-1)), rfl, hpr⟩

private theorem boolNot_exprSpec {prog : Prog} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {mods : ModSet} {e : CExpr}
    {Pe : Val → CTy → Mem → OSState → ModSet → Prop}
    (he : ExprSpec prog strictC17 ext Q env blks m os mods e Pe)
    (hi : ∀ v t m' os' mods', Pe v t m' os' mods' →
      ∃ b : Bool, Sem.isTruthy v = some b) :
    ExprSpec prog strictC17 ext Q env blks m os mods (.unary .logNot e)
      (fun rv rty m' os' mods' =>
        ∃ v t b, Pe v t m' os' mods' ∧ Sem.isTruthy v = some b ∧
          rv = .int .i32 (if b then 0 else 1) ∧ rty = .int .i32) := by
  refine ExprSpec.unary he ?_
  intro v t m' os' mods' hpe
  obtain ⟨b, hb⟩ := hi v t m' os' mods' hpe
  refine ⟨.int .i32 (if b then 0 else 1), .int .i32, ?_, v, t, b, hpe, hb, rfl, rfl⟩
  unfold Sem.evalUnary
  simp [hb]

/-! ## 4. Loop State, Distinctness Layout & Callee Wrappers -/

private theorem frameMod_of_blocks_eq {m m' : Mem}
    (hle : m.nextBlock ≤ m'.nextBlock) (heq : ∀ b, m'.blocks b = m.blocks b) :
    FrameMod m m' (fun _ => False) :=
  ⟨hle, fun b _ _ => heq b, fun b _ hle_b hs =>
    False.elim (Nat.not_lt_of_ge hle_b (lt_nextBlock_of_some (by rw [← heq b]; exact hs)))⟩

/-- Memory + pointer/slice state for all outer loop variables over frame `allBlks`. -/
def OuterLoopState (prog : Prog) (m0 : Mem) (gb : BlockId) (goff0 : Int64) (glen : Nat)
    (kb : BlockId) (koff0 : Int64) (klen : Nat) (allBlks : List BlockId)
    (posB endB offB keB mbB keyB : BlockId)
    (pidx oidx kidx : Nat) (mb : Val) (m : Mem) : Prop :=
  LocalFrameMem m0 m allBlks ∧
  MultibyteTableReady prog.tags m prog.globalEnv ∧
  pidx ≤ glen ∧ oidx ≤ glen ∧ kidx ≤ klen ∧
  PtrCell prog.tags m (.ptr posB 0) posB 0 (.ptr (.const_ (.int .u8)))
    (.ptr gb (Int64.ofInt (goff0.toInt + pidx))) ∧
  SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + pidx))) pidx ∧
  PtrCell prog.tags m (.ptr endB 0) endB 0 (.ptr (.const_ (.int .u8)))
    (.ptr gb (Int64.ofInt (goff0.toInt + glen))) ∧
  SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + glen))) glen ∧
  PtrCell prog.tags m (.ptr offB 0) offB 0 (.ptr (.const_ (.int .u8)))
    (.ptr gb (Int64.ofInt (goff0.toInt + oidx))) ∧
  SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + oidx))) oidx ∧
  PtrCell prog.tags m (.ptr keyB 0) keyB 0 (.ptr (.const_ (.int .i8)))
    (.ptr kb (Int64.ofInt (koff0.toInt + kidx))) ∧
  SlicePtr m kb koff0 klen (.ptr kb (Int64.ofInt (koff0.toInt + kidx))) kidx ∧
  PtrCell prog.tags m (.ptr keB 0) keB 0 (.ptr (.const_ (.int .i8)))
    (.ptr kb (Int64.ofInt (koff0.toInt + klen))) ∧
  SlicePtr m kb koff0 klen (.ptr kb (Int64.ofInt (koff0.toInt + klen))) klen ∧
  PtrCell prog.tags m (.ptr mbB 0) mbB 0 (.ptr (.const_ (.int .i8))) mb ∧
  (mb = .null ∨ ∃ mbidx, mbidx ≤ kidx ∧
    mb = .ptr kb (Int64.ofInt (koff0.toInt + mbidx)) ∧
    SlicePtr m kb koff0 klen mb mbidx)

def outerMeasure (glen pidx oidx : Nat) : Nat :=
  (glen - oidx) * (glen + 1) + (glen - pidx)

private theorem outerMeasure_lt_of_continue {glen oidx pidx oidx' pidx' : Nat}
    (ho' : oidx' ≤ glen) (hp' : pidx' ≤ glen) (hole : oidx ≤ oidx') (hplt : pidx < pidx') :
    outerMeasure glen pidx' oidx' < outerMeasure glen pidx oidx := by
  unfold outerMeasure
  by_cases heq : oidx = oidx'
  · subst heq; omega
  · have hstep : glen - oidx' + 1 ≤ glen - oidx := by omega
    have hmul : (glen - oidx' + 1) * (glen + 1) ≤ (glen - oidx) * (glen + 1) :=
      Nat.mul_le_mul_right _ hstep
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private theorem outerMeasure_lt_of_step {glen oidx pidx oidx' pidx' : Nat}
    (ho' : oidx' ≤ glen) (hp' : pidx' ≤ glen) (holt : oidx < oidx') :
    outerMeasure glen pidx' oidx' < outerMeasure glen pidx oidx := by
  unfold outerMeasure
  have hstep : glen - oidx' + 1 ≤ glen - oidx := by omega
  have hmul : (glen - oidx' + 1) * (glen + 1) ≤ (glen - oidx) * (glen + 1) :=
      Nat.mul_le_mul_right _ hstep
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Distinctness & frame membership of all stack/buffer blocks in the driver. -/
structure DriverLayout (m0 : Mem) (gb kb posB endB offB keB mbB keyB : BlockId)
    (outerBlks callBlks : List BlockId) (envOuter : Env) : Prop where
  gb_lt : gb < m0.nextBlock
  kb_lt : kb < m0.nextBlock
  pos_in : posB ∈ outerBlks
  end_in : endB ∈ outerBlks
  off_in : offB ∈ outerBlks
  ke_in : keB ∈ outerBlks
  mb_in : mbB ∈ outerBlks
  key_in : keyB ∈ callBlks
  lu_pos : envOuter.lookup "pos" = some (posB, .ptr (.const_ (.int .u8)))
  lu_end : envOuter.lookup "end" = some (endB, .ptr (.const_ (.int .u8)))
  lu_off : envOuter.lookup "offset" = some (offB, .ptr (.const_ (.int .u8)))
  lu_key : envOuter.lookup "key" = some (keyB, .ptr (.const_ (.int .i8)))
  lu_ke : envOuter.lookup "key_end" = some (keB, .ptr (.const_ (.int .i8)))
  lu_mb : envOuter.lookup "multibyte_start" = some (mbB, .ptr (.const_ (.int .i8)))
  nlu_GetNextOffset : envOuter.lookup "GetNextOffset" = none
  nlu_IsEOL : envOuter.lookup "IsEOL" = none
  nlu_IsMatch : envOuter.lookup "IsMatch" = none
  nlu_NextPos : envOuter.lookup "NextPos" = none
  nlu_GetReturnValue : envOuter.lookup "GetReturnValue" = none
  nlu_IsEndCharMatch : envOuter.lookup "IsEndCharMatch" = none
  pos_ne_end : posB ≠ endB
  pos_ne_off : posB ≠ offB
  pos_ne_ke : posB ≠ keB
  pos_ne_mb : posB ≠ mbB
  pos_ne_key : posB ≠ keyB
  end_ne_off : endB ≠ offB
  end_ne_ke : endB ≠ keB
  end_ne_mb : endB ≠ mbB
  end_ne_key : endB ≠ keyB
  off_ne_ke : offB ≠ keB
  off_ne_mb : offB ≠ mbB
  off_ne_key : offB ≠ keyB
  ke_ne_mb : keB ≠ mbB
  ke_ne_key : keB ≠ keyB
  mb_ne_key : mbB ≠ keyB

private theorem DriverLayout.stack_ne_buf {m0 m : Mem} {gb kb posB endB offB keB mbB keyB : BlockId}
    {outerBlks callBlks allBlks : List BlockId} {envOuter : Env}
    (dl : DriverLayout m0 gb kb posB endB offB keB mbB keyB outerBlks callBlks envOuter)
    (hf : LocalFrameMem m0 m allBlks)
    {s b : BlockId} (hs : s ∈ allBlks) (hb : b = gb ∨ b = kb) : b ≠ s := by
  have hs_ge := (hf.2.2.2.1 s hs).1
  rcases hb with rfl | rfl
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le dl.gb_lt hs_ge)
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le dl.kb_lt hs_ge)

private theorem outerLoopState_of_below_nextBlock {prog : Prog} {m0 m m' : Mem}
    {gb : BlockId} {goff0 : Int64} {glen : Nat} {kb : BlockId} {koff0 : Int64} {klen : Nat}
    {allBlks allBlks' : List BlockId} {posB endB offB keB mbB keyB : BlockId}
    {pidx oidx kidx : Nat} {mb : Val}
    (hs : OuterLoopState prog m0 gb goff0 glen kb koff0 klen allBlks
      posB endB offB keB mbB keyB pidx oidx kidx mb m)
    (hf' : LocalFrameMem m0 m' allBlks')
    (hagree : ∀ b, b < m.nextBlock → m'.blocks b = m.blocks b) :
    OuterLoopState prog m0 gb goff0 glen kb koff0 klen allBlks'
      posB endB offB keB mbB keyB pidx oidx kidx mb m' := by
  rcases hs with ⟨_, htab, hp, ho, hk, hpp, hsp, hpe, hse, hpo, hso, hpk, hsk, hpke, hske, hpm, hmb⟩
  have htab' : MultibyteTableReady prog.tags m' prog.globalEnv := by
    rcases htab with ⟨bt, tblk, hlu, hbm, hperm, hkind, hsz, hent⟩
    have hmeq := (hagree bt (lt_nextBlock_of_some hbm)).trans hbm
    refine ⟨bt, tblk, hlu, hmeq, hperm, hkind, hsz, fun idx hi => ?_⟩
    obtain ⟨bv, hrd, hrng⟩ := hent idx hi
    exact ⟨bv, (readVal_of_blocks_eq (hagree bt (lt_nextBlock_of_some hbm))).symm ▸ hrd, hrng⟩
  refine ⟨hf', htab', hp, ho, hk,
    hpp.of_blocks_eq (hagree posB (ptrCell_lt_nextBlock hpp)),
    slicePtr_mono (hagree gb (slicePtr_lt_nextBlock hsp)) hsp,
    hpe.of_blocks_eq (hagree endB (ptrCell_lt_nextBlock hpe)),
    slicePtr_mono (hagree gb (slicePtr_lt_nextBlock hse)) hse,
    hpo.of_blocks_eq (hagree offB (ptrCell_lt_nextBlock hpo)),
    slicePtr_mono (hagree gb (slicePtr_lt_nextBlock hso)) hso,
    hpk.of_blocks_eq (hagree keyB (ptrCell_lt_nextBlock hpk)),
    slicePtr_mono (hagree kb (slicePtr_lt_nextBlock hsk)) hsk,
    hpke.of_blocks_eq (hagree keB (ptrCell_lt_nextBlock hpke)),
    slicePtr_mono (hagree kb (slicePtr_lt_nextBlock hske)) hske,
    hpm.of_blocks_eq (hagree mbB (ptrCell_lt_nextBlock hpm)), ?_⟩
  rcases hmb with rfl | ⟨mbidx, hmbi, rfl, hspmb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨mbidx, hmbi, rfl, slicePtr_mono (hagree kb (slicePtr_lt_nextBlock hsk)) hspmb⟩

private theorem outerLoopState_of_blocks_eq {prog : Prog} {m0 m m' : Mem}
    {gb : BlockId} {goff0 : Int64} {glen : Nat} {kb : BlockId} {koff0 : Int64} {klen : Nat}
    {allBlks : List BlockId} {posB endB offB keB mbB keyB : BlockId}
    {pidx oidx kidx : Nat} {mb : Val}
    (hle : m.nextBlock ≤ m'.nextBlock) (heq : ∀ b, m'.blocks b = m.blocks b)
    (hs : OuterLoopState prog m0 gb goff0 glen kb koff0 klen allBlks
      posB endB offB keB mbB keyB pidx oidx kidx mb m) :
    OuterLoopState prog m0 gb goff0 glen kb koff0 klen allBlks
      posB endB offB keB mbB keyB pidx oidx kidx mb m' :=
  outerLoopState_of_below_nextBlock hs (localFrameMem_of_blocks_eq hs.1 hle heq) (fun b _ => heq b)

private theorem outerLoopState_of_write_other {prog : Prog} {m0 m m' : Mem}
    {gb : BlockId} {goff0 : Int64} {glen : Nat} {kb : BlockId} {koff0 : Int64} {klen : Nat}
    {allBlks : List BlockId} {posB endB offB keB mbB keyB cb : BlockId}
    {pidx oidx kidx : Nat} {mb : Val}
    (hmem : cb ∈ allBlks)
    (hnot : cb ≠ posB ∧ cb ≠ endB ∧ cb ≠ offB ∧ cb ≠ keB ∧ cb ≠ mbB ∧ cb ≠ keyB ∧ cb ≠ gb ∧ cb ≠ kb)
    (hf' : LocalFrameMem m0 m' allBlks)
    (heq : ∀ b, b ≠ cb → m'.blocks b = m.blocks b)
    (hs : OuterLoopState prog m0 gb goff0 glen kb koff0 klen allBlks
      posB endB offB keB mbB keyB pidx oidx kidx mb m) :
    OuterLoopState prog m0 gb goff0 glen kb koff0 klen allBlks
      posB endB offB keB mbB keyB pidx oidx kidx mb m' := by
  rcases hs with ⟨hf, htab, hp, ho, hk, hpp, hsp, hpe, hse, hpo, hso, hpk, hsk, hpke, hske, hpm, hmb⟩
  have htab' := multibyteTable_of_stack_changes (changed := [cb]) hf htab
    (fun b hb => heq b (fun h => hb (List.mem_singleton.mpr h)))
    (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hmem)
  refine ⟨hf', htab', hp, ho, hk,
    hpp.of_blocks_eq (heq posB hnot.1.symm),
    slicePtr_mono (heq gb hnot.2.2.2.2.2.2.1.symm) hsp,
    hpe.of_blocks_eq (heq endB hnot.2.1.symm),
    slicePtr_mono (heq gb hnot.2.2.2.2.2.2.1.symm) hse,
    hpo.of_blocks_eq (heq offB hnot.2.2.1.symm),
    slicePtr_mono (heq gb hnot.2.2.2.2.2.2.1.symm) hso,
    hpk.of_blocks_eq (heq keyB hnot.2.2.2.2.2.1.symm),
    slicePtr_mono (heq kb hnot.2.2.2.2.2.2.2.symm) hsk,
    hpke.of_blocks_eq (heq keB hnot.2.2.2.1.symm),
    slicePtr_mono (heq kb hnot.2.2.2.2.2.2.2.symm) hske,
    hpm.of_blocks_eq (heq mbB hnot.2.2.2.2.1.symm), ?_⟩
  rcases hmb with rfl | ⟨mbidx, hmbi, rfl, hspmb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨mbidx, hmbi, rfl, slicePtr_mono (heq kb hnot.2.2.2.2.2.2.2.symm) hspmb⟩

private theorem outerLoopState_freeStack_sub {prog : Prog} {m0 m : Mem}
    {gb : BlockId} {goff0 : Int64} {glen : Nat} {kb : BlockId} {koff0 : Int64} {klen : Nat}
    {drop keep : List BlockId} {posB endB offB keB mbB keyB : BlockId}
    {pidx oidx kidx : Nat} {mb : Val}
    (hnot : ∀ b ∈ drop, b ≠ posB ∧ b ≠ endB ∧ b ≠ offB ∧ b ≠ keB ∧ b ≠ mbB ∧ b ≠ keyB ∧ b ≠ gb ∧ b ≠ kb)
    (hs : OuterLoopState prog m0 gb goff0 glen kb koff0 klen (drop ++ keep)
      posB endB offB keB mbB keyB pidx oidx kidx mb m) :
    OuterLoopState prog m0 gb goff0 glen kb koff0 klen keep
      posB endB offB keB mbB keyB pidx oidx kidx mb (m.freeStack drop) := by
  rcases hs with ⟨hf, htab, hp, ho, hk, hpp, hsp, hpe, hse, hpo, hso, hpk, hsk, hpke, hske, hpm, hmb⟩
  have heq_not : ∀ b, b ∉ drop → (m.freeStack drop).blocks b = m.blocks b := fun b hb =>
    freeStack_blocks_not_mem m drop hb
  have htab' := multibyteTable_of_stack_changes hf htab heq_not (fun b hb => List.mem_append_left _ hb)
  have hnp : ∀ b, (b = posB ∨ b = endB ∨ b = offB ∨ b = keB ∨ b = mbB ∨ b = keyB ∨ b = gb ∨ b = kb) →
      (m.freeStack drop).blocks b = m.blocks b := fun b hb =>
    freeStack_blocks_not_mem m drop fun hin => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hnot b hin
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  refine ⟨hf.freeStack_sub, htab', hp, ho, hk,
    hpp.of_blocks_eq (hnp posB (Or.inl rfl)),
    slicePtr_mono (hnp gb (by simp)) hsp,
    hpe.of_blocks_eq (hnp endB (by simp)),
    slicePtr_mono (hnp gb (by simp)) hse,
    hpo.of_blocks_eq (hnp offB (by simp)),
    slicePtr_mono (hnp gb (by simp)) hso,
    hpk.of_blocks_eq (hnp keyB (by simp)),
    slicePtr_mono (hnp kb (by simp)) hsk,
    hpke.of_blocks_eq (hnp keB (by simp)),
    slicePtr_mono (hnp kb (by simp)) hske,
    hpm.of_blocks_eq (hnp mbB (by simp)), ?_⟩
  rcases hmb with rfl | ⟨mbidx, hmbi, rfl, hspmb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨mbidx, hmbi, rfl, slicePtr_mono (hnp kb (by simp)) hspmb⟩

private theorem getNextOffset_call_expr {prog : Prog} {ext : ExtHandler}
    (pf : LookupTUProgFacts prog) {Q : Val → Mem → OSState → Prop}
    {envOuter : Env} {outerBlks callBlks : List BlockId} {m0 m : Mem} {os : OSState}
    {gb : BlockId} {goff0 : Int64} {glen : Nat} {kb : BlockId} {koff0 : Int64} {klen : Nat}
    {posB endB offB keB mbB keyB : BlockId}
    {pidx oidx kidx : Nat} {mb : Val}
    (dl : DriverLayout m0 gb kb posB endB offB keB mbB keyB outerBlks callBlks envOuter)
    (hs : OuterLoopState prog m0 gb goff0 glen kb koff0 klen (outerBlks ++ callBlks)
      posB endB offB keB mbB keyB pidx oidx kidx mb m) :
    ExprSpec prog strictC17 ext Q envOuter outerBlks m os []
      (.call (.var "GetNextOffset") [.addrOf (.var "pos"), .var "end", .addrOf (.var "offset")])
      (fun rv rty m' _ _ =>
        rty = .int .i32 ∧
        ∃ (r : BitVec IntKind.i32.bits) (pidx' oidx' : Nat),
          rv = .int .i32 r ∧ (r.toNat = 0 ∨ r.toNat = 1) ∧
          oidx ≤ oidx' ∧ (r.toNat ≠ 0 → pidx < pidx') ∧
          OuterLoopState prog m0 gb goff0 glen kb koff0 klen (outerBlks ++ callBlks)
            posB endB offB keB mbB keyB pidx' oidx' kidx mb m') := by
  rcases hs with ⟨hf, htab, hp, ho, hk, hpp, hsp, hpe, hse, hpo, hso, hpk, hsk, hpke, hske, hpm, hmb⟩
  have hgp : gb ≠ posB := dl.stack_ne_buf hf (List.mem_append_left _ dl.pos_in) (.inl rfl)
  have hgo : gb ≠ offB := dl.stack_ne_buf hf (List.mem_append_left _ dl.off_in) (.inl rfl)
  refine ExprSpec.call_vcFn (specs := lookupDriverSpecs pf ext) lookupTU_fn_GetNextOffset
    (AnnStmt.ofCStmt lookupTU_fn_GetNextOffset.body)
    (fun m _ args => GetNextOffsetPre prog.tags posB offB 0 0 gb goff0 glen pidx oidx m args)
    (fun m _ _ rv m' _ => GetNextOffsetPost prog.tags posB offB 0 0 gb goff0 glen pidx oidx m rv m')
    (.addrOf (.var "pos")) [.var "end", .addrOf (.var "offset")]
    dl.nlu_GetNextOffset pf.enum_GetNextOffset pf.proto_GetNextOffset pf.fn_GetNextOffset rfl (.inl rfl)
    (by simp [lookupTU_fn_GetNextOffset, isScalarPlaceTy, CTy.unqual]) rfl
    (GetNextOffset_vc _ posB offB 0 0 gb goff0 glen pidx oidx)
    (fun _ _ _ _ m1 m2 _ hle heq ⟨hkp1, hle1, heq1, r, hrv, h01, pidx', oidx', hp', ho', hole, hplt,
        hpp1, hsp1, hpo1, hso1⟩ =>
      ⟨hkp1.trans (KindPreserved.of_blocks_eq heq), Nat.le_trans hle1 hle,
        fun b hb1 hb2 => (heq b).trans (heq1 b hb1 hb2), r, hrv, h01,
        pidx', oidx', hp', ho', hole, hplt, hpp1.of_blocks_eq (heq posB),
        slicePtr_mono (heq gb) hsp1, hpo1.of_blocks_eq (heq offB), slicePtr_mono (heq gb) hso1⟩)
    (exprList_three (expr_ptrCell_addrOf dl.lu_pos) (expr_ptrCell_var dl.lu_end rfl hpe)
      (expr_ptrCell_addrOf dl.lu_off)) ?_
  rintro vs m2 os2 ⟨hvs, hm2, hos2⟩
  subst m2; subst os2; subst vs
  have hco : Sem.coerceCallArgs m
      [.ptr (.ptr (.const_ (.int .u8))), .ptr (.const_ (.int .u8)), .ptr (.ptr (.const_ (.int .u8)))]
      false
      [(.ptr posB 0, .ptr (.ptr (.const_ (.int .u8)))),
       (.ptr gb (Int64.ofInt (goff0.toInt + glen)), .ptr (.const_ (.int .u8))),
       (.ptr offB 0, .ptr (.ptr (.const_ (.int .u8))))] =
      some [.ptr posB 0, .ptr gb (Int64.ofInt (goff0.toInt + glen)), .ptr offB 0] := by
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
      bind, Option.bind, pure, Pure.pure]
  refine ⟨_, hco, ⟨rfl, dl.pos_ne_off, hgp, hgo, hp, ho, hpp, hsp, hse, hpo, hso⟩, ?_⟩
  intro rv m' _ ⟨hkp', hle', heq', r, hrv, h01, pidx', oidx', hp', ho', hole, hplt, hpp', hsp', hpo', hso'⟩
  have heq_ch : ∀ b, b ∉ [posB, offB] → m'.blocks b = m.blocks b := fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    exact heq' b hb.1 hb.2
  have hsub : ∀ b ∈ [posB, offB], b ∈ outerBlks ++ callBlks := fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact List.mem_append_left _ dl.pos_in
    · exact List.mem_append_left _ dl.off_in
  have hgb_eq : m'.blocks gb = m.blocks gb := heq' gb hgp hgo
  have hkb_eq : m'.blocks kb = m.blocks kb :=
    heq' kb (dl.stack_ne_buf hf (List.mem_append_left _ dl.pos_in) (.inr rfl))
      (dl.stack_ne_buf hf (List.mem_append_left _ dl.off_in) (.inr rfl))
  refine ⟨rfl, r, pidx', oidx', hrv, h01, hole, hplt, ?_⟩
  refine ⟨localFrameMem_of_kindPreserved hf hkp' hle' heq_ch hsub,
    multibyteTable_of_stack_changes hf htab heq_ch hsub,
    hp', ho', hk, hpp', hsp',
    hpe.of_blocks_eq (heq' endB dl.pos_ne_end.symm dl.end_ne_off),
    slicePtr_mono hgb_eq hse,
    hpo', hso',
    hpk.of_blocks_eq (heq' keyB dl.pos_ne_key.symm dl.off_ne_key.symm),
    slicePtr_mono hkb_eq hsk,
    hpke.of_blocks_eq (heq' keB dl.pos_ne_ke.symm dl.off_ne_ke.symm),
    slicePtr_mono hkb_eq hske,
    hpm.of_blocks_eq (heq' mbB dl.pos_ne_mb.symm dl.off_ne_mb.symm), ?_⟩
  rcases hmb with rfl | ⟨mbidx, hmbi, rfl, hspmb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨mbidx, hmbi, rfl, slicePtr_mono hkb_eq hspmb⟩

private theorem isEOL_call_expr {prog : Prog} {ext : ExtHandler}
    (pf : LookupTUProgFacts prog) {Q : Val → Mem → OSState → Prop}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {gb : BlockId} {goff0 : Int64} {glen oidx : Nat}
    {offB endB : BlockId}
    (hnenv : env.lookup "IsEOL" = none)
    (hl_off : env.lookup "offset" = some (offB, .ptr (.const_ (.int .u8))))
    (hl_end : env.lookup "end" = some (endB, .ptr (.const_ (.int .u8))))
    (hpc_off : PtrCell prog.tags m (.ptr offB 0) offB 0 (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + oidx))))
    (hpc_end : PtrCell prog.tags m (.ptr endB 0) endB 0 (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + glen))))
    (hsp_o : SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + oidx))) oidx)
    (hsp_e : SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + glen))) glen) :
    ExprSpec prog strictC17 ext Q env blks m os []
      (.call (.var "IsEOL") [.var "offset", .var "end"])
      (fun rv rty m' _ _ =>
        rty = .int .i32 ∧
        m.nextBlock ≤ m'.nextBlock ∧ (∀ b, m'.blocks b = m.blocks b) ∧
        ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧ (r.toNat = 0 ∨ r.toNat = 1) ∧
          (r.toNat ≠ 0 → oidx < glen)) := by
  refine ExprSpec.call_vcFn (specs := lookupDriverSpecs pf ext) lookupTU_fn_IsEOL
    (AnnStmt.ofCStmt lookupTU_fn_IsEOL.body)
    (fun m _ args => IsEOLPre m args) (fun m _ args rv m' _ => IsEOLPost m args rv m')
    (.var "offset") [.var "end"]
    hnenv pf.enum_IsEOL pf.proto_IsEOL pf.fn_IsEOL rfl (.inl rfl)
    (by simp [lookupTU_fn_IsEOL, isScalarPlaceTy, CTy.unqual]) rfl
    (IsEOL_vc _)
    (fun _ _ _ _ m1 m2 _ hle heq ⟨⟨hle1, heq1⟩, r, hrv, h01, hne⟩ =>
      ⟨⟨Nat.le_trans hle1 hle, fun b => (heq b).trans (heq1 b)⟩, r, hrv, h01, hne⟩)
    (exprList_two (expr_ptrCell_var hl_off rfl hpc_off) (expr_ptrCell_var hl_end rfl hpc_end)) ?_
  rintro vs m2 os2 ⟨hvs, hm2, hos2⟩
  subst m2; subst os2; subst vs
  have hco : Sem.coerceCallArgs m
      [.ptr (.const_ (.int .u8)), .ptr (.const_ (.int .u8))] false
      [(.ptr gb (Int64.ofInt (goff0.toInt + oidx)), .ptr (.const_ (.int .u8))),
       (.ptr gb (Int64.ofInt (goff0.toInt + glen)), .ptr (.const_ (.int .u8)))] =
      some [.ptr gb (Int64.ofInt (goff0.toInt + oidx)),
            .ptr gb (Int64.ofInt (goff0.toInt + glen))] := by
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
      bind, Option.bind, pure, Pure.pure]
  refine ⟨_, hco, ⟨gb, goff0, glen, oidx, rfl, hsp_o, hsp_e⟩, ?_⟩
  intro rv m' _ ⟨⟨hle, heq⟩, r, hrv, h01, hne⟩
  refine ⟨rfl, hle, heq, r, hrv, h01, fun hr => ?_⟩
  have hneq := hne hr _ _ rfl
  by_cases hge : oidx = glen
  · subst hge; exact False.elim (hneq rfl)
  · have := hsp_o.2.1; omega

private theorem matchCall_expr {prog : Prog} {ext : ExtHandler}
    (pf : LookupTUProgFacts prog) {Q : Val → Mem → OSState → Prop}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {gb : BlockId} {goff0 : Int64} {glen oidx : Nat}
    {kb : BlockId} {koff0 : Int64} {klen kidx : Nat} {mb : Val}
    {offB endB keyB mbB : BlockId}
    (fn : FnDef) (hfn : prog.fns fn.name = some fn)
    (hnenv : env.lookup fn.name = none) (henum : Sem.enumConst? prog.tags fn.name = none)
    (hproto : prog.fnProtos fn.name = some (.int .i32,
      [.ptr (.const_ (.int .u8)), .ptr (.const_ (.int .u8)),
       .ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))], false))
    (hparams : fn.params =
      [{ name := "offset", ty := .ptr (.const_ (.int .u8)) },
       { name := "end", ty := .ptr (.const_ (.int .u8)) },
       { name := "key", ty := .ptr (.const_ (.int .i8)) },
       { name := "multibyte_start", ty := .ptr (.const_ (.int .i8)) }])
    (hret : fn.retTy = .int .i32) (hnvar : fn.variadic = false)
    (herase : (AnnStmt.ofCStmt fn.body).erase = fn.body)
    (hvc : vcFn prog strictC17 (lookupDriverSpecs pf ext) fn (AnnStmt.ofCStmt fn.body)
      (fun m _ args => IsMatchPre prog.tags prog.globalEnv m args)
      (fun m _ args rv m' _ => IsMatchPost m args rv m'))
    (hl_off : env.lookup "offset" = some (offB, .ptr (.const_ (.int .u8))))
    (hl_end : env.lookup "end" = some (endB, .ptr (.const_ (.int .u8))))
    (hl_key : env.lookup "key" = some (keyB, .ptr (.const_ (.int .i8))))
    (hl_mb : env.lookup "multibyte_start" = some (mbB, .ptr (.const_ (.int .i8))))
    (htab : MultibyteTableReady prog.tags m prog.globalEnv)
    (hpc_off : PtrCell prog.tags m (.ptr offB 0) offB 0 (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + oidx))))
    (hpc_end : PtrCell prog.tags m (.ptr endB 0) endB 0 (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + glen))))
    (hpc_key : PtrCell prog.tags m (.ptr keyB 0) keyB 0 (.ptr (.const_ (.int .i8)))
      (.ptr kb (Int64.ofInt (koff0.toInt + kidx))))
    (hpc_mb : PtrCell prog.tags m (.ptr mbB 0) mbB 0 (.ptr (.const_ (.int .i8))) mb)
    (hsp_o : SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + oidx))) oidx)
    (hsp_e : SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + glen))) glen)
    (hsp_k : SlicePtr m kb koff0 klen (.ptr kb (Int64.ofInt (koff0.toInt + kidx))) kidx)
    (hklt : kidx < klen)
    (hmb : mb = .null ∨ ∃ mbidx, mbidx ≤ kidx ∧
      mb = .ptr kb (Int64.ofInt (koff0.toInt + mbidx)) ∧ SlicePtr m kb koff0 klen mb mbidx) :
    ExprSpec prog strictC17 ext Q env blks m os []
      (.call (.var fn.name) [.var "offset", .var "end", .var "key", .var "multibyte_start"])
      (fun rv rty m' _ _ =>
        rty = .int .i32 ∧
        m.nextBlock ≤ m'.nextBlock ∧ (∀ b, m'.blocks b = m.blocks b) ∧
        ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧ (r.toNat = 0 ∨ r.toNat = 1) ∧
          (r.toNat ≠ 0 → oidx < glen)) := by
  refine ExprSpec.call_vcFn (specs := lookupDriverSpecs pf ext) fn (AnnStmt.ofCStmt fn.body)
    (fun m _ args => IsMatchPre prog.tags prog.globalEnv m args)
    (fun m _ args rv m' _ => IsMatchPost m args rv m')
    (.var "offset") [.var "end", .var "key", .var "multibyte_start"]
    hnenv henum hproto hfn hnvar (Or.inl (by rw [hret]; rfl))
    (by rw [hparams]; simp [isScalarPlaceTy, CTy.unqual]) herase hvc
    (fun _ _ _ _ m1 m2 _ hle heq ⟨⟨hle1, heq1⟩, r, hrv, h01, hne⟩ =>
      ⟨⟨Nat.le_trans hle1 hle, fun b => (heq b).trans (heq1 b)⟩, r, hrv, h01, hne⟩)
    (exprList_four (expr_ptrCell_var hl_off rfl hpc_off) (expr_ptrCell_var hl_end rfl hpc_end)
      (expr_ptrCell_var hl_key rfl hpc_key) (expr_ptrCell_var hl_mb rfl hpc_mb)) ?_
  rintro vs m2 os2 ⟨hvs, hm2, hos2⟩
  subst m2; subst os2; subst vs
  have hmb_ptr : mb = .null ∨ ∃ b' o', mb = .ptr b' o' := by
    rcases hmb with rfl | ⟨_, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  have hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) false
      [(.ptr gb (Int64.ofInt (goff0.toInt + oidx)), .ptr (.const_ (.int .u8))),
       (.ptr gb (Int64.ofInt (goff0.toInt + glen)), .ptr (.const_ (.int .u8))),
       (.ptr kb (Int64.ofInt (koff0.toInt + kidx)), .ptr (.const_ (.int .i8))),
       (mb, .ptr (.const_ (.int .i8)))] =
      some [.ptr gb (Int64.ofInt (goff0.toInt + oidx)),
            .ptr gb (Int64.ofInt (goff0.toInt + glen)),
            .ptr kb (Int64.ofInt (koff0.toInt + kidx)), mb] := by
    rw [hparams]
    rcases hmb_ptr with rfl | ⟨_, _, rfl⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        bind, Option.bind, pure, Pure.pure]
  refine ⟨_, hco, ⟨htab, gb, goff0, glen, oidx, kb, koff0, klen, kidx, mb, rfl,
    hsp_o, hsp_e, hsp_k, hklt, hmb⟩, ?_⟩
  intro rv m' _ ⟨⟨hle, heq⟩, r, hrv, h01, hne⟩
  refine ⟨hret, hle, heq, r, hrv, h01, fun hr => ?_⟩
  have hneq := hne hr _ _ _ _ rfl
  by_cases hge : oidx = glen
  · subst hge; exact False.elim (hneq rfl)
  · have := hsp_o.2.1; omega

private theorem nextPos_call_outer {prog : Prog} {ext : ExtHandler}
    (pf : LookupTUProgFacts prog) {Q : Val → Mem → OSState → Prop}
    {env : Env} {blks outerBlks callBlks allBlks : List BlockId}
    {m0 m : Mem} {os : OSState} {rt : CTy}
    {gb : BlockId} {goff0 : Int64} {glen : Nat} {kb : BlockId} {koff0 : Int64} {klen : Nat}
    {posB endB offB keB mbB keyB : BlockId} {envOuter : Env}
    {pidx oidx kidx : Nat} {mb : Val}
    (dl : DriverLayout m0 gb kb posB endB offB keB mbB keyB outerBlks callBlks envOuter)
    (hoff_in : offB ∈ allBlks) (hkey_in : keyB ∈ allBlks) (hmb_in : mbB ∈ allBlks)
    (hs : OuterLoopState prog m0 gb goff0 glen kb koff0 klen allBlks
      posB endB offB keB mbB keyB pidx oidx kidx mb m)
    (hnenv : env.lookup "NextPos" = none)
    (hl_off : env.lookup "offset" = some (offB, .ptr (.const_ (.int .u8))))
    (hl_key : env.lookup "key" = some (keyB, .ptr (.const_ (.int .i8))))
    (hl_mb : env.lookup "multibyte_start" = some (mbB, .ptr (.const_ (.int .i8))))
    (holt : oidx < glen) (hklt : kidx < klen) :
    StmtSpecEx prog strictC17 ext Q env blks m os rt
      (.expr (.call (.var "NextPos") [.addrOf (.var "offset"), .addrOf (.var "key"), .addrOf (.var "multibyte_start")]))
      (fun e' b' m' _ => e' = env ∧ b' = blks ∧
        (∀ b, b ≠ offB → b ≠ keyB → b ≠ mbB → m'.blocks b = m.blocks b) ∧
        ∃ kidx' mb',
          keyMeasure klen kidx' mb' < keyMeasure klen kidx mb ∧
          OuterLoopState prog m0 gb goff0 glen kb koff0 klen allBlks
            posB endB offB keB mbB keyB pidx (oidx + 1) kidx' mb' m')
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False) := by
  rcases hs with ⟨hf, htab, hp, ho, hk, hpp, hsp, hpe, hse, hpo, hso, hpk, hsk, hpke, hske, hpm, hmb⟩
  have hgp : gb ≠ offB := dl.stack_ne_buf hf hoff_in (.inl rfl)
  have hgk : gb ≠ keyB := dl.stack_ne_buf hf hkey_in (.inl rfl)
  have hgm : gb ≠ mbB := dl.stack_ne_buf hf hmb_in (.inl rfl)
  have hkp : kb ≠ offB := dl.stack_ne_buf hf hoff_in (.inr rfl)
  have hkk : kb ≠ keyB := dl.stack_ne_buf hf hkey_in (.inr rfl)
  have hkm_kb : kb ≠ mbB := dl.stack_ne_buf hf hmb_in (.inr rfl)
  have hexpr : ExprSpec prog strictC17 ext Q env blks m os []
      (.call (.var "NextPos") [.addrOf (.var "offset"), .addrOf (.var "key"), .addrOf (.var "multibyte_start")])
      (fun _ _ m' _ _ =>
        (∀ b, b ≠ offB → b ≠ keyB → b ≠ mbB → m'.blocks b = m.blocks b) ∧
        ∃ kidx' mb',
          keyMeasure klen kidx' mb' < keyMeasure klen kidx mb ∧
          OuterLoopState prog m0 gb goff0 glen kb koff0 klen allBlks
            posB endB offB keB mbB keyB pidx (oidx + 1) kidx' mb' m') := by
    refine ExprSpec.call_vcFn (specs := lookupDriverSpecs pf ext) lookupTU_fn_NextPos
      (AnnStmt.ofCStmt lookupTU_fn_NextPos.body)
      (fun m _ args => NextPosPre prog.tags prog.globalEnv offB keyB mbB 0 0 0
        gb goff0 glen oidx kb koff0 klen kidx mb m args)
      (fun m _ _ rv m' _ => NextPosPost prog.tags offB keyB mbB 0 0 0
        gb goff0 glen oidx kb koff0 klen kidx mb m rv m')
      (.addrOf (.var "offset")) [.addrOf (.var "key"), .addrOf (.var "multibyte_start")]
      hnenv pf.enum_NextPos pf.proto_NextPos pf.fn_NextPos rfl
      (.inr ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (by simp [lookupTU_fn_NextPos, isScalarPlaceTy, CTy.unqual]) rfl
      (NextPos_vc (hfn_ml := pf.fn_GetMultibyteLength) (hstat_ml := pf.stat_multibyteTable)
        pf.nstat_NP_ML pf.enum_ML pf.proto_GetMultibyteLength _ rfl
        offB keyB mbB 0 0 0 gb goff0 glen oidx kb koff0 klen kidx mb)
      (fun _ _ _ _ m1 m2 _ hle heq ⟨hrv, hkp1, hle1, heq1, hpo1, hso1, kidx', mb', hk', hpk1, hsk1, hpm1, hmb1, hmeas⟩ =>
        ⟨hrv, hkp1.trans (KindPreserved.of_blocks_eq heq), Nat.le_trans hle1 hle,
          fun b hb1 hb2 hb3 => (heq b).trans (heq1 b hb1 hb2 hb3),
          hpo1.of_blocks_eq (heq offB), slicePtr_mono (heq gb) hso1,
          kidx', mb', hk', hpk1.of_blocks_eq (heq keyB), slicePtr_mono (heq kb) hsk1,
          hpm1.of_blocks_eq (heq mbB),
          by
            rcases hmb1 with rfl | ⟨mbidx', hmbi, rfl, hspmb⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨mbidx', hmbi, rfl, slicePtr_mono (heq kb) hspmb⟩,
          hmeas⟩)
      (exprList_three (expr_ptrCell_addrOf hl_off) (expr_ptrCell_addrOf hl_key)
        (expr_ptrCell_addrOf hl_mb)) ?_
    rintro vs m2 os2 ⟨hvs, hm2, hos2⟩
    subst m2; subst os2; subst vs
    have hco : Sem.coerceCallArgs m
        [.ptr (.ptr (.const_ (.int .u8))), .ptr (.ptr (.const_ (.int .i8))), .ptr (.ptr (.const_ (.int .i8)))]
        false
        [(.ptr offB 0, .ptr (.ptr (.const_ (.int .u8)))),
         (.ptr keyB 0, .ptr (.ptr (.const_ (.int .i8)))),
         (.ptr mbB 0, .ptr (.ptr (.const_ (.int .i8))))] =
        some [.ptr offB 0, .ptr keyB 0, .ptr mbB 0] := by
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        bind, Option.bind, pure, Pure.pure]
    refine ⟨_, hco, ⟨htab, rfl, dl.off_ne_key, dl.off_ne_mb, dl.mb_ne_key.symm,
      hgp, hgk, hgm, hkp, hkk, hkm_kb, holt, hklt, hpo, hso, hpk, hsk, hpm, hmb⟩, ?_⟩
    intro rv m' _ ⟨_, hkp', hle', heq', hpo', hso', kidx', mb', hk', hpk', hsk', hpm', hmb', hmeas⟩
    have heq_ch : ∀ b, b ∉ [offB, keyB, mbB] → m'.blocks b = m.blocks b := fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
      exact heq' b hb.1 hb.2.1 hb.2.2
    have hsub : ∀ b ∈ [offB, keyB, mbB], b ∈ allBlks := fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    have hf' := localFrameMem_of_kindPreserved hf hkp' hle' heq_ch hsub
    have htab' := multibyteTable_of_stack_changes hf htab heq_ch hsub
    have hgb_eq : m'.blocks gb = m.blocks gb := heq' gb hgp hgk hgm
    have hkb_eq : m'.blocks kb = m.blocks kb := heq' kb hkp hkk hkm_kb
    refine ⟨heq', kidx', mb', hmeas,
      hf', htab', hp, by omega, hk',
      hpp.of_blocks_eq (heq' posB dl.pos_ne_off dl.pos_ne_key dl.pos_ne_mb),
      slicePtr_mono hgb_eq hsp,
      hpe.of_blocks_eq (heq' endB dl.end_ne_off dl.end_ne_key dl.end_ne_mb),
      slicePtr_mono hgb_eq hse,
      hpo', hso', hpk', hsk',
      hpke.of_blocks_eq (heq' keB dl.off_ne_ke.symm dl.ke_ne_key dl.ke_ne_mb),
      slicePtr_mono hkb_eq hske, hpm', hmb'⟩
  refine StmtSpecEx.mono (StmtSpecEx.expr hexpr) ?_ ?_ ?_ ?_
  · rintro e' b' m' os' ⟨rfl, rfl, _, _, _, heq', kidx', mb', hm, hs'⟩
    exact ⟨rfl, rfl, heq', kidx', mb', hm, hs'⟩
  · intro _ _ _ _ h; exact False.elim h
  · intro _ _ _ _ h; exact False.elim h
  · intro _ _ _ _ h; exact False.elim h

private theorem getReturnValue_call_expr {prog : Prog} {ext : ExtHandler}
    (pf : LookupTUProgFacts prog) {Q : Val → Mem → OSState → Prop}
    {env : Env} {blks : List BlockId} {m0 m : Mem} {os : OSState}
    {gb : BlockId} {goff0 : Int64} {glen oidx : Nat}
    {kb : BlockId} {koff0 : Int64} {klen kidx : Nat} {mb : Val}
    {offB endB mbB rvB : BlockId} {allBlks : List BlockId}
    (hrv_in : rvB ∈ allBlks)
    (hf : LocalFrameMem m0 m allBlks)
    (hnenv : env.lookup "GetReturnValue" = none)
    (hl_off : env.lookup "offset" = some (offB, .ptr (.const_ (.int .u8))))
    (hl_end : env.lookup "end" = some (endB, .ptr (.const_ (.int .u8))))
    (hl_mb : env.lookup "multibyte_start" = some (mbB, .ptr (.const_ (.int .i8))))
    (hl_rv : env.lookup "return_value" = some (rvB, .int .i32))
    (hpc_off : PtrCell prog.tags m (.ptr offB 0) offB 0 (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + oidx))))
    (hpc_end : PtrCell prog.tags m (.ptr endB 0) endB 0 (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + glen))))
    (hpc_mb : PtrCell prog.tags m (.ptr mbB 0) mbB 0 (.ptr (.const_ (.int .i8))) mb)
    (hsp_o : SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + oidx))) oidx)
    (hsp_e : SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + glen))) glen)
    (hmb : mb = .null ∨ ∃ mbidx, mbidx ≤ kidx ∧
      mb = .ptr kb (Int64.ofInt (koff0.toInt + mbidx)) ∧ SlicePtr m kb koff0 klen mb mbidx)
    (hic : IntCell m (.ptr rvB 0) rvB 0) :
    ExprSpec prog strictC17 ext Q env blks m os []
      (.call (.var "GetReturnValue") [.var "offset", .var "end", .var "multibyte_start", .addrOf (.var "return_value")])
      (fun rv rty m' _ _ =>
        rty = .int .i32 ∧
        LocalFrameMem m0 m' allBlks ∧
        (∀ b, b ≠ rvB → m'.blocks b = m.blocks b) ∧
        ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧ (r.toNat = 0 ∨ r.toNat = 1) ∧
          (r.toNat ≠ 0 → ∃ val : BitVec IntKind.i32.bits,
            Sem.readVal prog.tags m' rvB 0 (.int .i32) = some (.int .i32 val))) := by
  refine ExprSpec.call_vcFn (specs := lookupDriverSpecs pf ext) lookupTU_fn_GetReturnValue
    (AnnStmt.ofCStmt lookupTU_fn_GetReturnValue.body)
    (fun m _ args => GetReturnValuePre m args) (fun m _ args rv m' _ => GetReturnValuePost prog.tags m args rv m')
    (.var "offset") [.var "end", .var "multibyte_start", .addrOf (.var "return_value")]
    hnenv pf.enum_GetReturnValue pf.proto_GetReturnValue pf.fn_GetReturnValue rfl (.inl rfl)
    (by simp [lookupTU_fn_GetReturnValue, isScalarPlaceTy, CTy.unqual]) rfl
    (GetReturnValue_vc _)
    (fun _ _ _ _ m1 m2 _ hle heq ⟨hkp1, hle1, hce1, r, hrv, h01⟩ =>
      ⟨hkp1.trans (KindPreserved.of_blocks_eq heq), Nat.le_trans hle1 hle,
        fun op ep mb1 rvp1 rvb1 rvoff1 h1 hc1 =>
          let ⟨hb1, hic1, hr1⟩ := hce1 op ep mb1 rvp1 rvb1 rvoff1 h1 hc1
          ⟨fun b hb => (heq b).trans (hb1 b hb), hic1.of_blocks_eq (heq rvb1),
            fun hnz => by
              obtain ⟨v, hv⟩ := hr1 hnz
              exact ⟨v, (readVal_of_blocks_eq (heq rvb1)).symm ▸ hv⟩⟩,
        r, hrv, h01⟩)
    (exprList_four (expr_ptrCell_var hl_off rfl hpc_off) (expr_ptrCell_var hl_end rfl hpc_end)
      (expr_ptrCell_var hl_mb rfl hpc_mb) (expr_ptrCell_addrOf hl_rv)) ?_
  rintro vs m2 os2 ⟨hvs, hm2, hos2⟩
  subst m2; subst os2; subst vs
  have hmb_ptr : mb = .null ∨ ∃ b' o', mb = .ptr b' o' := by
    rcases hmb with rfl | ⟨_, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  have hco : Sem.coerceCallArgs m
      [.ptr (.const_ (.int .u8)), .ptr (.const_ (.int .u8)),
       .ptr (.const_ (.int .i8)), .ptr (.int .i32)]
      false
      [(.ptr gb (Int64.ofInt (goff0.toInt + oidx)), .ptr (.const_ (.int .u8))),
       (.ptr gb (Int64.ofInt (goff0.toInt + glen)), .ptr (.const_ (.int .u8))),
       (mb, .ptr (.const_ (.int .i8))),
       (.ptr rvB 0, .ptr (.int .i32))] =
      some [.ptr gb (Int64.ofInt (goff0.toInt + oidx)),
            .ptr gb (Int64.ofInt (goff0.toInt + glen)),
            mb, .ptr rvB 0] := by
    rcases hmb_ptr with rfl | ⟨_, _, rfl⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        bind, Option.bind, pure, Pure.pure]
  refine ⟨_, hco, ⟨gb, goff0, glen, oidx, mb, .ptr rvB 0, rvB, 0, rfl, hsp_o, hsp_e, hmb_ptr, hic⟩, ?_⟩
  intro rv m' _ ⟨hkp', hle', hce', r, hrv, h01⟩
  obtain ⟨hne', hic', hrd'⟩ := hce' _ _ _ (.ptr rvB 0) rvB 0 rfl hic
  have heq_ch : ∀ b, b ∉ [rvB] → m'.blocks b = m.blocks b := fun b hb =>
    hne' b (fun he => hb (he ▸ .head _))
  have hsub : ∀ b ∈ [rvB], b ∈ allBlks := fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact hrv_in
  refine ⟨rfl, localFrameMem_of_kindPreserved hf hkp' hle' heq_ch hsub, hne', r, hrv, h01,
    fun hnz => hrd' (hrv ▸ fun he => hnz (by
      have := congrArg (fun v => match v with | .int _ bv => bv.toNat | _ => 0) he
      simpa using this))⟩

/-! ## 5. Inner Block & Outer Loop Statements -/

private theorem didConsume_check_stmts {prog : Prog} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {dc : BitVec IntKind.i32.bits}
    (hdc : LocalIntSlot env m "did_consume" (.int .i32) .i32 dc)
    {PR : Val → List BlockId → Mem → OSState → Prop}
    {PC : Env → List BlockId → Mem → OSState → Prop}
    (hret : dc.toNat ≠ 0 → PR (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) blks m os)
    (hcont : dc.toNat = 0 → PC env blks m os) :
    StmtsSpecEx prog strictC17 ext Q env blks m os (.int .i32)
      [ CStmt.ifStmt (.var "did_consume") (.returnStmt (some (.unary .neg (.lit 1 .i32 .none .dec none)))) none,
        .continueStmt ]
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) PC PR := by
  refine StmtsSpecEx.cons
    (StmtSpecEx.ifStmt
      (Pc := fun rv rty m' os' _ => rv = .int .i32 dc ∧ rty = .int .i32 ∧ m' = m ∧ os' = os)
      (PN := fun e b m' os' => e = env ∧ b = blks ∧ m' = m ∧ os' = os ∧ dc.toNat = 0)
      (ExprSpec.mono (PureExprSpec.var_int hdc (fun _ _ => modSet_conflicts_nil _ _ _)).to_expr
        (fun _ _ _ _ _ ⟨⟨hv, hty⟩, hm, hos, _⟩ => ⟨hv, hty, hm, hos⟩))
      (fun _ _ _ _ _ ⟨hrv, _⟩ => ⟨dc.toNat != 0, by simp [hrv, Sem.isTruthy]⟩)
      (fun _ _ _ _ _ ⟨hrv, hrty, hm', hos'⟩ ht => by
        subst hm' hos'
        have hnz : dc.toNat ≠ 0 := by simpa [hrv, Sem.isTruthy] using ht
        exact StmtSpecEx.mono (retNegOne_stmtSpec (hret hnz))
          (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
          (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => h))
      (fun _ _ _ _ _ ⟨hrv, _, hm', hos'⟩ hf => by
        subst hm' hos'
        have hz : dc.toNat = 0 := by simpa [hrv, Sem.isTruthy] using hf
        exact ⟨rfl, rfl, rfl, rfl, hz⟩))
    (fun _ _ _ _ ⟨rfl, rfl, rfl, rfl, hz⟩ =>
      StmtsSpecEx.singleton (StmtSpecEx.mono (StmtSpecEx.continueStmt _ _ _ _ _ _ _ _ _)
        (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ => hcont hz)
        (fun _ _ _ _ h => False.elim h)))

/-- Proves termination, safety, and frame invariants of the inner loop:
`while (!IsEOL(offset, end) && key != key_end) { if (!IsMatch(...)) return -1; NextPos(...); }`. -/
private theorem innerWhile_stmtSpec {prog : Prog} {ext : ExtHandler}
    (pf : LookupTUProgFacts prog) {Q : Val → Mem → OSState → Prop}
    {envOuter : Env} {blks outerBlks callBlks : List BlockId}
    {m0 m_init : Mem} {os_init : OSState}
    {gb : BlockId} {goff0 : Int64} {glen : Nat}
    {kb : BlockId} {koff0 : Int64} {klen : Nat}
    {posB endB offB keB mbB keyB dcB : BlockId}
    {pidx oidx_init kidx_init : Nat} {mb_init : Val}
    (dl : DriverLayout m0 gb kb posB endB offB keB mbB keyB outerBlks callBlks envOuter)
    (hdc_ne : dcB ≠ offB ∧ dcB ≠ keyB ∧ dcB ≠ mbB)
    (hdc_init : LocalIntSlot (("did_consume", dcB, .int .i32) :: envOuter) m_init "did_consume" (.int .i32) .i32 1)
    (hs_init : OuterLoopState prog m0 gb goff0 glen kb koff0 klen (dcB :: outerBlks ++ callBlks)
      posB endB offB keB mbB keyB pidx oidx_init kidx_init mb_init m_init)
    (PR : Val → List BlockId → Mem → OSState → Prop)
    (hret_neg1 : ∀ m' os', LocalFrameMem m0 m' (dcB :: outerBlks ++ callBlks) →
      PR (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) blks m' os') :
    StmtSpecEx prog strictC17 ext Q
      (("did_consume", dcB, .int .i32) :: envOuter) blks m_init os_init (.int .i32)
      (.whileStmt
        (.logAnd (.unary .logNot (.call (.var "IsEOL") [.var "offset", .var "end"]))
          (.binary .ne (.var "key") (.var "key_end")))
        (.block
          [ CStmt.ifStmt (.unary .logNot (.call (.var "IsMatch") [.var "offset", .var "end", .var "key", .var "multibyte_start"]))
              (.returnStmt (some (.unary .neg (.lit 1 .i32 .none .dec none)))) none,
            .expr (.call (.var "NextPos") [.addrOf (.var "offset"), .addrOf (.var "key"), .addrOf (.var "multibyte_start")]) ]))
      (fun e' b' m' _ =>
        e' = (("did_consume", dcB, .int .i32) :: envOuter) ∧ b' = blks ∧
        LocalIntSlot (("did_consume", dcB, .int .i32) :: envOuter) m' "did_consume" (.int .i32) .i32 1 ∧
        ∃ oidx' kidx' mb', oidx_init ≤ oidx' ∧
          OuterLoopState prog m0 gb goff0 glen kb koff0 klen (dcB :: outerBlks ++ callBlks)
            posB endB offB keB mbB keyB pidx oidx' kidx' mb' m')
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) PR := by
  let envI := ("did_consume", dcB, .int .i32) :: envOuter
  let allB := dcB :: outerBlks ++ callBlks
  let Inv : Nat → Env → List BlockId → Mem → OSState → Prop := fun n e b m _ =>
    e = envI ∧ b = blks ∧
    LocalIntSlot envI m "did_consume" (.int .i32) .i32 1 ∧
    ∃ oidx kidx mb,
      oidx_init ≤ oidx ∧ n = keyMeasure klen kidx mb ∧
      OuterLoopState prog m0 gb goff0 glen kb koff0 klen allB
        posB endB offB keB mbB keyB pidx oidx kidx mb m
  refine StmtSpecEx.whileStmt Inv (n0 := keyMeasure klen kidx_init mb_init)
    ⟨rfl, rfl, hdc_init, oidx_init, kidx_init, mb_init, Nat.le_refl _, rfl, hs_init⟩ ?_
  rintro n e b m os ⟨rfl, hb_eq, hdc, oidx, kidx, mb, ho_ge, hnm, hs⟩
  subst b hnm
  have hso_copy := hs
  rcases hs with ⟨hf, htab, hp, ho, hk, hpp, hsp, hpe, hse, hpo, hso, hpk, hsk, hpke, hske, hpm, hmb⟩
  have hl_off : envI.lookup "offset" = some (offB, .ptr (.const_ (.int .u8))) := by
    dsimp [envI, List.lookup]; exact dl.lu_off
  have hl_end : envI.lookup "end" = some (endB, .ptr (.const_ (.int .u8))) := by
    dsimp [envI, List.lookup]; exact dl.lu_end
  have hl_key : envI.lookup "key" = some (keyB, .ptr (.const_ (.int .i8))) := by
    dsimp [envI, List.lookup]; exact dl.lu_key
  have hl_ke : envI.lookup "key_end" = some (keB, .ptr (.const_ (.int .i8))) := by
    dsimp [envI, List.lookup]; exact dl.lu_ke
  have hl_mb : envI.lookup "multibyte_start" = some (mbB, .ptr (.const_ (.int .i8))) := by
    dsimp [envI, List.lookup]; exact dl.lu_mb
  have hn_iseol : envI.lookup "IsEOL" = none := by
    dsimp [envI, List.lookup]; exact dl.nlu_IsEOL
  have hn_ismatch : envI.lookup "IsMatch" = none := by
    dsimp [envI, List.lookup]; exact dl.nlu_IsMatch
  have hn_nextpos : envI.lookup "NextPos" = none := by
    dsimp [envI, List.lookup]; exact dl.nlu_NextPos
  have hcond : ExprSpec prog strictC17 ext Q envI blks m os []
      (.logAnd (.unary .logNot (.call (.var "IsEOL") [.var "offset", .var "end"]))
        (.binary .ne (.var "key") (.var "key_end")))
      (fun rv _ m' _ _ =>
        m.nextBlock ≤ m'.nextBlock ∧ (∀ x, m'.blocks x = m.blocks x) ∧
        (∃ bc : Bool, Sem.isTruthy rv = some bc) ∧
        (Sem.isTruthy rv = some true → kidx < klen)) := by
    refine ExprSpec.logAnd
      (boolNot_exprSpec (isEOL_call_expr pf hn_iseol hl_off hl_end hpo hpe hso hse)
        (fun _ _ _ _ _ ⟨_, _, _, r, hrv, _, _⟩ => ⟨r.toNat != 0, by simp [hrv, Sem.isTruthy]⟩))
      (fun rv1 _ m1 os1 _ ⟨_, _, b1, ⟨_, hle1, heq1, _, _, _, _⟩, hb1, hrv1, _⟩ hfalse => by
        cases b1 with
        | true => exact ⟨hle1, heq1, ⟨false, rfl⟩, fun hbad => by cases hbad⟩
        | false =>
          exfalso; simp only [hrv1, Sem.isTruthy, Bool.false_eq_true, ↓reduceIte] at hfalse
          revert hfalse; decide)
      (fun rv1 _ m1 os1 _ ⟨_, _, b1, ⟨_, hle1, heq1, _, _, _, _⟩, hb1, hrv1, _⟩ htrue => by
        have hb1f : b1 = false := by
          cases b1 with
          | false => rfl
          | true => simp [hrv1, Sem.isTruthy] at htrue
        subst hb1f
        have hpk1 := hpk.of_blocks_eq (heq1 keyB)
        have hpke1 := hpke.of_blocks_eq (heq1 keB)
        have hsk1 := slicePtr_mono (heq1 kb) hsk
        have hske1 := slicePtr_mono (heq1 kb) hske
        refine ExprSpec.mono
          (ptrCell_eq_cmp_expr (prog := prog) (ext := ext) (Q := Q) (env := envI) (blks := blks)
            (.inr rfl) hl_key rfl hl_ke rfl hpk1 hpke1 hsk1 hske1) ?_
        rintro rv2 rty2 m2 os2 mods2 ⟨bv2, rfl, rfl, rfl, rfl, htr2⟩
        refine ⟨!decide (kidx = klen), by simpa using htr2, hle1, heq1,
          ⟨!decide (kidx = klen), by
            by_cases he : kidx = klen <;> simp [he, Sem.isTruthy, IntKind.bits]⟩,
          fun ht2 => by
            by_cases he : kidx = klen
            · simp [he, Sem.isTruthy] at ht2
            · omega⟩)
      (fun rv1 _ _ _ _ ⟨_, _, b1, _, _, hrv1, _⟩ => by
        subst hrv1; exact ⟨!b1, by cases b1 <;> simp [Sem.isTruthy, IntKind.bits]⟩)
  refine ⟨_, hcond,
    (fun _ _ _ _ _ ⟨_, _, htr, _⟩ => htr),
    (fun _ _ m' _ _ ⟨hle', heq', _, _⟩ _ => by
      have hdc' := hdc.preserve_frameMod (frameMod_of_blocks_eq hle' heq')
        (fun b _ _ _ => not_false)
      exact ⟨rfl, rfl, hdc', oidx, kidx, mb, ho_ge,
        outerLoopState_of_blocks_eq hle' heq' hso_copy⟩),
    ?_⟩
  rintro _ _ m' os' _ ⟨hle', heq', _, hkt⟩ ht
  have hklt := hkt ht
  have hdc' := hdc.preserve_frameMod (frameMod_of_blocks_eq hle' heq') (fun _ _ _ _ => not_false)
  have hs' := outerLoopState_of_blocks_eq hle' heq' hso_copy
  rcases hs' with ⟨hf', htab', _, _, _, _, _, hpe', hse', hpo', hso', hpk', hsk', _, _, hpm', hmb'⟩
  have hmatch_expr := matchCall_expr (prog := prog) (ext := ext) (Q := Q) (blks := []) (os := os')
    pf lookupTU_fn_IsMatch
    pf.fn_IsMatch hn_ismatch pf.enum_IsMatch pf.proto_IsMatch rfl rfl rfl rfl
    (IsMatch_vc (hfn_ml := pf.fn_GetMultibyteLength) (hstat_ml := pf.stat_multibyteTable)
      (hnstat_ml := pf.nstat_IMU_ML) (henum_ml := pf.enum_ML) (hproto_ml := pf.proto_GetMultibyteLength)
      (hspec_ml_fn := pf.fn_IsMatchUnchecked) pf.nstat_IM_IMU pf.enum_IMU pf.proto_IsMatchUnchecked
      (lookupDriverSpecs pf ext) rfl)
    hl_off hl_end hl_key hl_mb htab' hpo' hpe' hpk' hpm' hso' hse' hsk' hklt hmb'
  refine ⟨fun e b m' _ => e = envI ∧ b = blks ∧
      LocalIntSlot envI m' "did_consume" (.int .i32) .i32 1 ∧
      ∃ oidx' kidx' mb',
        oidx_init ≤ oidx' ∧ keyMeasure klen kidx' mb' < keyMeasure klen kidx mb ∧
        OuterLoopState prog m0 gb goff0 glen kb koff0 klen allB
          posB endB offB keB mbB keyB pidx oidx' kidx' mb' m',
    fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => False.elim h⟩
  · refine StmtSpecEx.mono
      (StmtSpecEx.block_cons
        (PNi := fun e b m' _ => e = envI ∧ b = [] ∧
          LocalIntSlot envI m' "did_consume" (.int .i32) .i32 1 ∧
          ∃ kidx' mb',
            keyMeasure klen kidx' mb' < keyMeasure klen kidx mb ∧
            OuterLoopState prog m0 gb goff0 glen kb koff0 klen allB
              posB endB offB keB mbB keyB pidx (oidx + 1) kidx' mb' m')
        (PBi := fun _ _ _ _ => False) (PCi := fun _ _ _ _ => False)
        (PRi := fun v b m os => b = [] ∧ PR v blks m os)
        (StmtsSpecEx.cons
          (P1 := fun e b m1 _ => e = envI ∧ b = [] ∧
            m'.nextBlock ≤ m1.nextBlock ∧ (∀ b, m1.blocks b = m'.blocks b) ∧ oidx < glen)
          (StmtSpecEx.ifStmt
            (Pc := fun rv rty m1 _ _ =>
              rty = .int .i32 ∧ m'.nextBlock ≤ m1.nextBlock ∧ (∀ b, m1.blocks b = m'.blocks b) ∧
              ∃ bm : Bool, rv = .int .i32 (if bm then 0 else 1) ∧ (bm = true → oidx < glen))
            (ExprSpec.mono
              (boolNot_exprSpec hmatch_expr
                (fun _ _ _ _ _ ⟨_, _, _, r, hrv, _, _⟩ => ⟨r.toNat != 0, by simp [hrv, Sem.isTruthy]⟩))
              (by
                rintro rv _ m1 _ _ ⟨v, t, bm, ⟨rfl, hle1, heq1, r, rfl, h01, hlt_o⟩, hb, rfl, rfl⟩
                exact ⟨rfl, hle1, heq1, bm, rfl, fun hbm => by
                  have hnz : r.toNat ≠ 0 := by simpa [hbm, Sem.isTruthy] using hb
                  exact hlt_o hnz⟩))
            (fun rv1 _ _ _ _ ⟨_, _, _, bm, hrv1, _⟩ => by
              subst hrv1; exact ⟨!bm, by cases bm <;> simp [Sem.isTruthy, IntKind.bits]⟩)
            (fun rv1 _ m1 os1 _ ⟨_, hle1, heq1, _, _, _⟩ _ =>
              StmtSpecEx.mono (retNegOne_stmtSpec ⟨rfl, hret_neg1 m1 os1 (localFrameMem_of_blocks_eq hf' hle1 heq1)⟩)
                (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
                (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => h))
            (fun rv1 _ m1 os1 _ ⟨_, hle1, heq1, bm, hrv1, hlt_o⟩ hf_not => by
              have hbm_t : bm = true := by
                cases bm with
                | true => rfl
                | false => simp [hrv1, Sem.isTruthy, IntKind.bits] at hf_not
              exact ⟨rfl, rfl, hle1, heq1, hlt_o hbm_t⟩))
          (fun e1 b1 m1 os1 ⟨he1, hb1, hle1, heq1, holt⟩ => by
            subst he1 hb1
            have hdc1 := hdc'.preserve_frameMod (frameMod_of_blocks_eq hle1 heq1) (fun _ _ _ _ => not_false)
            have hso1 := outerLoopState_of_blocks_eq (Nat.le_trans hle' hle1)
              (fun b => (heq1 b).trans (heq' b)) hso_copy
            have hnp := nextPos_call_outer (prog := prog) (ext := ext) (Q := Q) (blks := [])
              (os := os1) (rt := .int .i32) pf dl
              (allBlks := allB)
              (.tail _ (List.mem_append_left _ dl.off_in))
              (.tail _ (List.mem_append_right _ dl.key_in))
              (.tail _ (List.mem_append_left _ dl.mb_in))
              hso1 hn_nextpos hl_off hl_key hl_mb holt hklt
            refine StmtsSpecEx.singleton (StmtSpecEx.mono hnp ?_ ?_ ?_ ?_)
            · rintro e2 b2 m2 os2 ⟨rfl, rfl, heq2, kidx', mb', hm_dec, hos2_loop⟩
              have hagree_dc : m2.blocks dcB = m1.blocks dcB := heq2 dcB hdc_ne.1 hdc_ne.2.1 hdc_ne.2.2
              have hl_dcI : envI.lookup "did_consume" = some (dcB, .int .i32) := by rfl
              have hdc2 : LocalIntSlot envI m2 "did_consume" (.int .i32) .i32 1 := by
                rcases hdc1 with ⟨b, blk, hlu, hty, hbm, hrw, hsz, hal, hrd⟩
                rw [hl_dcI] at hlu; cases hlu
                exact ⟨dcB, blk, hl_dcI, hty, (hagree_dc ▸ hbm), hrw, hsz, hal,
                  by unfold Mem.readBytes at hrd ⊢; rw [hagree_dc]; exact hrd⟩
              exact ⟨rfl, rfl, hdc2, kidx', mb', hm_dec, hos2_loop⟩
            · intro _ _ _ _ h; exact False.elim h
            · intro _ _ _ _ h; exact False.elim h
            · intro _ _ _ _ h; exact False.elim h)))
      (fun e b m2 os2 ⟨he, hb, e0, b0, m0', hm', he0, hb0, hdc2, kidx', mb', hm_dec, hos2⟩ => by
        subst he hb hm' he0 hb0
        rw [freeStack_nil]
        exact ⟨rfl, rfl, hdc2, oidx + 1, kidx', mb', by omega, hm_dec, hos2⟩)
      (fun _ _ _ _ ⟨_, _, _, _, _, _, h⟩ => False.elim h)
      (fun _ _ _ _ ⟨_, _, _, _, _, _, h⟩ => False.elim h)
      (fun v b m2 os2 ⟨hb, b0, m0', hm', hb0, hp⟩ => by
        subst hb hm' hb0; rwa [freeStack_nil])
  · rintro e1 b1 m2 os2 ⟨rfl, rfl, hdc2, oidx', kidx', mb', ho_ge', hm_dec, hos2⟩
    exact ⟨keyMeasure klen kidx' mb', hm_dec, rfl, rfl, hdc2, oidx', kidx', mb', ho_ge', rfl, hos2⟩

/-! ## 6. Outer Body & Top-Level `LookupStringInFixedSet_safe` -/

/-- Entry precondition for `LookupStringInFixedSet(graph, length, key, key_length)`. -/
def LookupStringInFixedSetPre (tags : TypeEnv) (gEnv : Env) (m : Mem) (args : List Val) : Prop :=
  MultibyteTableReady tags m gEnv ∧
  ∃ (graph key : Val) (length key_length : BitVec IntKind.u64.bits),
    args = [graph, .int .u64 length, key, .int .u64 key_length] ∧
    (graph = .null ∨ ∃ gb goff0, graph = .ptr gb goff0 ∧ BufSlice m gb goff0 length.toNat) ∧
    (key = .null ∨ ∃ kb koff0, key = .ptr kb koff0 ∧ BufSlice m kb koff0 key_length.toNat)

private theorem alloc_ptrCell_of_writePlace {tags : TypeEnv} {m m1 m2 : Mem}
    {sz al : Nat} {ba : UInt64} {h1 : sz < ptrDiffLimit} {h2 : 0 < al} {h3 : ba.toNat % al = 0}
    {ty el : CTy} {v : Val} {r : ExprRes} {vty : CTy}
    (hty : ty.unqual = .ptr el) (hsz : 8 ≤ sz) (hal : al = 8) (hvt : ValScalarTyped (.ptr el) v)
    (hm1 : m1 = (m.alloc sz al .rw .stack ba (fun _ => .undef) h1 h2 h3).2)
    (hwp : Sem.writePlace tags m1 m.nextBlock 0 ty.stripConst (.rval v vty) = some (r, m2)) :
    PtrCell tags m2 (.ptr m.nextBlock 0) m.nextBlock 0 ty v := by
  subst hm1
  have hbm1 : (m.alloc sz al .rw .stack ba (fun _ => .undef) h1 h2 h3).2.blocks m.nextBlock =
      some ⟨sz, al, .rw, .stack, ba, fun _ => .undef, h1, h2, h3⟩ := alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have hin : Mem.inBounds ⟨sz, al, .rw, .stack, ba, fun _ => .undef, h1, h2, h3⟩ 0 8 = true := by
    unfold Mem.inBounds; simp [Int64.toInt_zero]; omega
  have hal_blk : Mem.isAligned ⟨sz, al, .rw, .stack, ba, fun _ => .undef, h1, h2, h3⟩ 0 8 = true := by
    unfold Mem.isAligned; simp [Int64.toInt_zero]; subst hal; exact h3
  unfold Sem.writePlace at hwp
  have hnc : ty.stripConst.isConst = false := stripConst_isConst ty
  have hcast : Sem.castVal (m.alloc sz al .rw .stack ba (fun _ => .undef) h1 h2 h3).2
      ty.stripConst v = some v := by
    unfold Sem.castVal; rw [stripConst_unqual, hty]
    rcases hvt with rfl | ⟨_, _, rfl⟩ <;> rfl
  simp only [stripConst_unqual, hty, hcast, bind, Option.bind] at hwp
  cases hw : Sem.writeVal (m.alloc sz al .rw .stack ba (fun _ => .undef) h1 h2 h3).2
      m.nextBlock 0 ty.stripConst v with
  | none => simp [hw] at hwp
  | some m2' =>
    simp only [hw, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hwp
    rcases hwp with ⟨_, rfl⟩
    have hsz_t : sizeofTy tags ty.stripConst = 8 := by
      rw [← sizeofTy_unqual, stripConst_unqual, hty, sizeofTy_ptr]
    have hal_t : alignofTy tags ty.stripConst = 8 := by
      rw [← alignofTy_unqual, stripConst_unqual, hty, alignofTy_ptr]
    have hvt_s : ValScalarTyped ty.stripConst v := by
      unfold ValScalarTyped; rw [stripConst_unqual, hty]; exact hvt
    obtain ⟨_, hwr', _, hrd'⟩ := writeVal_scalar_some hnc hbm1 rfl
      (hsz_t ▸ hin) (hal_t ▸ hal_blk) hvt_s
    rw [hw] at hwr'; cases hwr'
    obtain ⟨_, _, hm2eq⟩ := writeVal_blocks_eq hbm1 hw
    have hrd_ty : Sem.readVal tags m2' m.nextBlock 0 ty = some v := by
      unfold Sem.readVal at hrd' ⊢
      rw [stripConst_unqual] at hrd'; exact hrd'
    exact ⟨rfl, _, hm2eq, rfl, hin, hal_blk, hrd_ty⟩

private theorem writePlace_uninitPtrCell {tags : TypeEnv} {m : Mem}
    {b : BlockId} {blk : Block} {ty el : CTy} {v : Val}
    (hty : ty.unqual = .ptr el) (hnc : ty.isConst = false)
    (hbm : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hin : Mem.inBounds blk 0 8 = true) (hal : Mem.isAligned blk 0 8 = true)
    (hvt : ValScalarTyped (.ptr el) v) :
    ∃ m', Sem.writeVal m b 0 ty v = some m' ∧
      Sem.writePlace tags m b 0 ty (.rval v (.ptr el)) = some (.rval v ty, m') ∧
      m'.nextBlock = m.nextBlock ∧ (∀ b', b' ≠ b → m'.blocks b' = m.blocks b') ∧
      PtrCell tags m' (.ptr b 0) b 0 ty v := by
  have hsz_t : sizeofTy tags ty = 8 := by rw [← sizeofTy_unqual, hty, sizeofTy_ptr]
  have hal_t : alignofTy tags ty = 8 := by rw [← alignofTy_unqual, hty, alignofTy_ptr]
  have hv_pos : v = .null ∨ ∃ bp op, v = .ptr bp op := by
    rcases hvt with rfl | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  have hvt_t : ValScalarTyped ty v := by
    unfold ValScalarTyped; rw [hty]; exact hv_pos
  obtain ⟨m', hw, _, hrd'⟩ := writeVal_scalar_some hnc hbm hrw (hsz_t ▸ hin) (hal_t ▸ hal) hvt_t
  obtain ⟨_, _, hbeq⟩ := writeVal_blocks_eq hbm hw
  have hcast : Sem.castVal m ty v = some v := by
    unfold Sem.castVal; rw [hty]; rcases hv_pos with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hwp : Sem.writePlace tags m b 0 ty (.rval v (.ptr el)) = some (.rval v ty, m') := by
    unfold Sem.writePlace
    simp only [hty, hcast, hw, bind, Option.bind, pure, Pure.pure]
  exact ⟨m', hw, hwp, writeVal_nextBlock hw, fun b' hne => writeVal_blocks_ne hw hne,
    rfl, _, hbeq, hrw, hin, hal, hrd'⟩

private theorem slicePtr_zero_of_bufSlice {m : Mem} {b : BlockId} {off0 : Int64} {len : Nat}
    (hb : BufSlice m b off0 len) :
    SlicePtr m b off0 len (.ptr b off0) 0 := by
  refine ⟨hb, Nat.zero_le _, ?_⟩
  have heq : Int64.ofInt (off0.toInt + (0 : Nat)) = off0 := by
    apply congrArg (fun x => ({ toUInt64 := { toBitVec := x } } : Int64))
    simp
  rw [heq]

private theorem alloc_int32_uninit {env : Env} {m m1 : Mem} {x : String}
    {base : UInt64} {bid : BlockId} {tags : TypeEnv}
    {hsz : max 1 (C99.sizeofTy tags (.int .i32)) < ptrDiffLimit}
    {hal : 0 < max 1 (C99.alignofTy tags (.int .i32))}
    (hba : base.toNat % max 1 (C99.alignofTy tags (.int .i32)) = 0)
    (halloc : m.alloc (max 1 (C99.sizeofTy tags (.int .i32)))
      (max 1 (C99.alignofTy tags (.int .i32))) .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1)) :
    UninitLocalIntSlot ((x, bid, .int .i32) :: env) m1 x (.int .i32) .i32 := by
  have hbid : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have hm1 : m1 = (m.alloc (max 1 (C99.sizeofTy tags (.int .i32)))
      (max 1 (C99.alignofTy tags (.int .i32))) .rw .stack base (fun _ => .undef) hsz hal hba).2 :=
    (congrArg Prod.snd halloc).symm
  subst hbid hm1
  have hbm1 : (m.alloc (max 1 (C99.sizeofTy tags (.int .i32)))
      (max 1 (C99.alignofTy tags (.int .i32))) .rw .stack base (fun _ => .undef) hsz hal hba).2.blocks m.nextBlock =
      some ⟨max 1 (C99.sizeofTy tags (.int .i32)),
        max 1 (C99.alignofTy tags (.int .i32)), .rw, .stack, base, fun _ => .undef, hsz, hal, hba⟩ :=
    alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have hsz4 : IntKind.i32.bytes ≤ max 1 (C99.sizeofTy tags (.int .i32)) := by
    rw [sizeofTy_int]; decide
  have hal4 : max 1 (C99.alignofTy tags (.int .i32)) = IntKind.i32.align := by
    rw [alignofTy_int]; decide
  refine ⟨m.nextBlock, _, by simp, rfl, rfl, hbm1, rfl, hsz4, ?_⟩
  rw [isAligned_iff]
  refine ⟨by simp [Int64.toInt_zero], by decide, ?_⟩
  rw [hal4] at hba
  simpa [Int64.toInt_zero] using hba

private theorem outerBody_stmtSpec {prog : Prog} {ext : ExtHandler}
    (pf : LookupTUProgFacts prog) {Q : Val → Mem → OSState → Prop}
    {envOuter : Env} {outerBlks callBlks : List BlockId}
    {m0 m_entry : Mem} {os_entry : OSState}
    {gb : BlockId} {goff0 : Int64} {glen : Nat}
    {kb : BlockId} {koff0 : Int64} {klen : Nat}
    {posB endB offB keB mbB keyB : BlockId}
    {pidx_entry oidx_entry kidx_entry pidx0 oidx0 : Nat} {mb0 : Val}
    (dl : DriverLayout m0 gb kb posB endB offB keB mbB keyB outerBlks callBlks envOuter)
    (hole0 : oidx_entry ≤ oidx0) (hplt0 : pidx_entry < pidx0)
    (hs0 : OuterLoopState prog m0 gb goff0 glen kb koff0 klen (outerBlks ++ callBlks)
      posB endB offB keB mbB keyB pidx0 oidx0 kidx_entry mb0 m_entry)
    (PR : Val → List BlockId → Mem → OSState → Prop)
    (hret_ok : ∀ (v : Val) (r : BitVec IntKind.i32.bits) (m' : Mem) (os' : OSState),
      v = .int .i32 r → LocalFrameMem m0 m' (outerBlks ++ callBlks) →
      PR v outerBlks m' os') :
    StmtSpecEx prog strictC17 ext Q envOuter outerBlks m_entry os_entry (.int .i32)
      (.block
        [ .decl (VarDecl.mk "did_consume" (.int .i32) false (some (.expr (.lit 0 .i32 .none .dec none)))),
          CStmt.ifStmt
            (.logAnd (.binary .ne (.var "key") (.var "key_end"))
              (.unary .logNot (.call (.var "IsEOL") [.var "offset", .var "end"])))
            (.block
              [ CStmt.ifStmt
                  (.unary .logNot (.call (.var "IsMatch") [.var "offset", .var "end", .var "key", .var "multibyte_start"]))
                  .continueStmt none,
                .expr (.assign .eq (.var "did_consume") (.lit 1 .i32 .none .dec none)),
                .expr (.call (.var "NextPos") [.addrOf (.var "offset"), .addrOf (.var "key"), .addrOf (.var "multibyte_start")]),
                .whileStmt
                  (.logAnd (.unary .logNot (.call (.var "IsEOL") [.var "offset", .var "end"]))
                    (.binary .ne (.var "key") (.var "key_end")))
                  (.block
                    [ CStmt.ifStmt
                        (.unary .logNot (.call (.var "IsMatch") [.var "offset", .var "end", .var "key", .var "multibyte_start"]))
                        (.returnStmt (some (.unary .neg (.lit 1 .i32 .none .dec none)))) none,
                      .expr (.call (.var "NextPos") [.addrOf (.var "offset"), .addrOf (.var "key"), .addrOf (.var "multibyte_start")]) ]) ])
            none,
          CStmt.ifStmt (.binary .eq (.var "key") (.var "key_end"))
            (.block
              [ .decl (VarDecl.mk "return_value" (.int .i32) false none),
                CStmt.ifStmt
                  (.call (.var "GetReturnValue") [.var "offset", .var "end", .var "multibyte_start", .addrOf (.var "return_value")])
                  (.returnStmt (some (.var "return_value"))) none,
                CStmt.ifStmt (.var "did_consume")
                  (.returnStmt (some (.unary .neg (.lit 1 .i32 .none .dec none)))) none,
                .continueStmt ])
            none,
          CStmt.ifStmt
            (.unary .logNot (.call (.var "IsEndCharMatch") [.var "offset", .var "end", .var "key", .var "multibyte_start"]))
            (.block
              [ CStmt.ifStmt (.var "did_consume")
                  (.returnStmt (some (.unary .neg (.lit 1 .i32 .none .dec none)))) none,
                .continueStmt ])
            none,
          .expr (.call (.var "NextPos") [.addrOf (.var "offset"), .addrOf (.var "key"), .addrOf (.var "multibyte_start")]),
          .expr (.assign .eq (.var "pos") (.var "offset")) ])
      (fun e' b' m' _ => e' = envOuter ∧ b' = outerBlks ∧
        ∃ pidx' oidx' kidx' mb',
          oidx_entry < oidx' ∧
          OuterLoopState prog m0 gb goff0 glen kb koff0 klen (outerBlks ++ callBlks)
            posB endB offB keB mbB keyB pidx' oidx' kidx' mb' m')
      (fun _ _ _ _ => False)
      (fun e' b' m' _ => e' = envOuter ∧ b' = outerBlks ∧
        ∃ pidx' oidx' kidx' mb',
          oidx_entry ≤ oidx' ∧ (oidx' = oidx_entry → pidx_entry < pidx') ∧
          OuterLoopState prog m0 gb goff0 glen kb koff0 klen (outerBlks ++ callBlks)
            posB endB offB keB mbB keyB pidx' oidx' kidx' mb' m')
      PR := by
  let PNi_blk : Env → List BlockId → Mem → OSState → Prop := fun _ b m _ =>
    ∃ pidx' oidx' kidx' mb',
      oidx_entry < oidx' ∧
      (∀ c ∈ b, c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb) ∧
      OuterLoopState prog m0 gb goff0 glen kb koff0 klen (b ++ outerBlks ++ callBlks)
        posB endB offB keB mbB keyB pidx' oidx' kidx' mb' m
  let PCi_blk : Env → List BlockId → Mem → OSState → Prop := fun _ b m _ =>
    ∃ pidx' oidx' kidx' mb',
      (∀ c ∈ b, c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb) ∧
      oidx_entry ≤ oidx' ∧ (oidx' = oidx_entry → pidx_entry < pidx') ∧
      OuterLoopState prog m0 gb goff0 glen kb koff0 klen (b ++ outerBlks ++ callBlks)
        posB endB offB keB mbB keyB pidx' oidx' kidx' mb' m
  let PRi_blk : Val → List BlockId → Mem → OSState → Prop := fun v b m _ =>
    ∃ r : BitVec IntKind.i32.bits, v = .int .i32 r ∧
      LocalFrameMem m0 m (b ++ outerBlks ++ callBlks)
  refine StmtSpecEx.mono
    (StmtSpecEx.block_cons (PNi := PNi_blk) (PBi := fun _ _ _ _ => False) (PCi := PCi_blk) (PRi := PRi_blk) ?_)
    (fun e b m' os' ⟨he, hb, e0, b0, m0', hm', pidx', oidx', kidx', mb', ho', hnot_d, hs'⟩ => by
      subst he hb hm'
      exact ⟨rfl, rfl, pidx', oidx', kidx', mb', ho', outerLoopState_freeStack_sub hnot_d
        (by simpa [List.append_assoc] using hs')⟩)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, hbad⟩ => False.elim hbad)
    (fun e b m' os' ⟨he, hb, e0, b0, m0', hm', pidx', oidx', kidx', mb', hnot_d, hole', hp', hs'⟩ => by
      subst he hb hm'
      exact ⟨rfl, rfl, pidx', oidx', kidx', mb', hole', hp', outerLoopState_freeStack_sub hnot_d
        (by simpa [List.append_assoc] using hs')⟩)
    (fun v b m' os' ⟨hb, b0, m0', hm', r, hrv, hf0⟩ => by
      subst hb hm'
      exact hret_ok v r (m0'.freeStack b0) os' hrv
        (LocalFrameMem.freeStack_sub (by simpa [List.append_assoc] using hf0)))
  -- Step 1: `int did_consume = 0;`
  let AfterDC : Env → List BlockId → Mem → OSState → Prop := fun e b m _ =>
    ∃ dcB, e = ("did_consume", dcB, .int .i32) :: envOuter ∧ b = [dcB] ∧
      LocalIntSlot (("did_consume", dcB, .int .i32) :: envOuter) m "did_consume" (.int .i32) .i32 0 ∧
      OuterLoopState prog m0 gb goff0 glen kb koff0 klen (dcB :: outerBlks ++ callBlks)
        posB endB offB keB mbB keyB pidx0 oidx0 kidx_entry mb0 m ∧
      (∀ c ∈ [dcB], c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb)
  refine StmtsSpecEx.cons (P1 := AfterDC) ?_ ?_
  · refine StmtSpecEx.decl (StmtSpecEx.decls_some rfl rfl
      (by rw [sizeofTy_int, ptrDiffLimit_val]; decide) (by rw [alignofTy_int]; decide)
      (PureExprSpec.lit prog strictC17 ext Q envOuter [] m_entry os_entry [] 0 .i32 .none .dec none).to_expr ?_)
    rintro _ _ m' os' _ ⟨⟨rfl, rfl⟩, hm', hos', _⟩ base dcB m1 hba halloc
    subst m' os'
    have hbid : dcB = m_entry.nextBlock := (congrArg Prod.fst halloc).symm
    let envDC := ("did_consume", dcB, .int .i32) :: envOuter
    have hu := alloc_int32_uninit (env := envOuter) (x := "did_consume") hba halloc
    obtain ⟨b', m2, hl', hwp, hdc2, hfr12⟩ :=
      hu.writePlace_int_some prog.tags (v := Sem.ofIntCast .i32 0) (t' := .int .i32) (iv := 0)
        (by simp [Sem.castVal, Sem.ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?])
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl'
    rcases hl' with ⟨rfl, _⟩
    have hm1 : m1 = (m_entry.alloc
        (max 1 (sizeofTy prog.tags (.int .i32)))
        (max 1 (alignofTy prog.tags (.int .i32))) .rw .stack base (fun _ => .undef)
        (by rw [sizeofTy_int, ptrDiffLimit_val]; decide) (by rw [alignofTy_int]; decide) hba).2 :=
      (congrArg Prod.snd halloc).symm
    have hnb1 : m1.nextBlock = m_entry.nextBlock + 1 := by
      rw [hm1]; exact alloc_snd_nextBlock _ _ _ _ _ _ _ _ _ _
    have hagree : ∀ b, b < m_entry.nextBlock → m2.blocks b = m_entry.blocks b := fun b hlt => by
      have hne : b ≠ dcB := by rw [hbid]; exact Nat.ne_of_lt hlt
      rw [hfr12.blocks_eq_of_notin (by rw [hnb1]; exact Nat.lt_succ_of_lt hlt) hne,
        hm1, alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (by rw [← hbid]; exact hne)]
    have hf2 : LocalFrameMem m0 m2 (dcB :: outerBlks ++ callBlks) :=
      localFrameMem_of_writePlace (hs0.1.alloc_stack halloc) (.head _) hwp
    have hs2 : OuterLoopState prog m0 gb goff0 glen kb koff0 klen (dcB :: outerBlks ++ callBlks)
        posB endB offB keB mbB keyB pidx0 oidx0 kidx_entry mb0 m2 :=
      outerLoopState_of_below_nextBlock hs0 hf2 hagree
    have hdc_lt : ∀ b ∈ outerBlks ++ callBlks, b < dcB := fun b hb => by
      obtain ⟨_, blk, hbm, _⟩ := hs0.1.2.2.2.1 b hb
      rw [hbid]; exact lt_nextBlock_of_some hbm
    have hnot_dc : ∀ c ∈ [dcB],
        c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb := by
      intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      refine ⟨(Nat.ne_of_lt (hdc_lt posB (List.mem_append_left _ dl.pos_in))).symm,
        (Nat.ne_of_lt (hdc_lt endB (List.mem_append_left _ dl.end_in))).symm,
        (Nat.ne_of_lt (hdc_lt offB (List.mem_append_left _ dl.off_in))).symm,
        (Nat.ne_of_lt (hdc_lt keB (List.mem_append_left _ dl.ke_in))).symm,
        (Nat.ne_of_lt (hdc_lt mbB (List.mem_append_left _ dl.mb_in))).symm,
        (Nat.ne_of_lt (hdc_lt keyB (List.mem_append_right _ dl.key_in))).symm,
        (by rw [hbid]; exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le dl.gb_lt hs0.1.1)).symm),
        (by rw [hbid]; exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le dl.kb_lt hs0.1.1)).symm)⟩
    refine ⟨_, m2, hwp, ?_⟩
    exact StmtSpecEx.mono (StmtSpecEx.decls_nil _ _ _ _ envDC [dcB] m2 os_entry _)
      (fun e b m' os' ⟨he, hb, hm', hos'⟩ => by
        subst he hb hm' hos'; exact ⟨dcB, rfl, rfl, hdc2, hs2, hnot_dc⟩)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
  -- Remaining 5 statements in outer loop body with `dcB` on stack
  rintro _ _ m2 _ ⟨dcB, rfl, rfl, hdc2, hs2, hnot_dc⟩
  let envDC := ("did_consume", dcB, .int .i32) :: envOuter
  let allDC := dcB :: outerBlks ++ callBlks
  have hdc_ne := hnot_dc dcB (.head _)
  have hl_dc : envDC.lookup "did_consume" = some (dcB, .int .i32) := by rfl
  have hl_pos : envDC.lookup "pos" = some (posB, .ptr (.const_ (.int .u8))) := by
    dsimp [envDC, List.lookup]; exact dl.lu_pos
  have hl_end : envDC.lookup "end" = some (endB, .ptr (.const_ (.int .u8))) := by
    dsimp [envDC, List.lookup]; exact dl.lu_end
  have hl_off : envDC.lookup "offset" = some (offB, .ptr (.const_ (.int .u8))) := by
    dsimp [envDC, List.lookup]; exact dl.lu_off
  have hl_key : envDC.lookup "key" = some (keyB, .ptr (.const_ (.int .i8))) := by
    dsimp [envDC, List.lookup]; exact dl.lu_key
  have hl_ke : envDC.lookup "key_end" = some (keB, .ptr (.const_ (.int .i8))) := by
    dsimp [envDC, List.lookup]; exact dl.lu_ke
  have hl_mb : envDC.lookup "multibyte_start" = some (mbB, .ptr (.const_ (.int .i8))) := by
    dsimp [envDC, List.lookup]; exact dl.lu_mb
  have hn_iseol : envDC.lookup "IsEOL" = none := by dsimp [envDC, List.lookup]; exact dl.nlu_IsEOL
  have hn_ismatch : envDC.lookup "IsMatch" = none := by dsimp [envDC, List.lookup]; exact dl.nlu_IsMatch
  have hn_nextpos : envDC.lookup "NextPos" = none := by dsimp [envDC, List.lookup]; exact dl.nlu_NextPos
  have hn_grv : envDC.lookup "GetReturnValue" = none := by dsimp [envDC, List.lookup]; exact dl.nlu_GetReturnValue
  have hn_iecm : envDC.lookup "IsEndCharMatch" = none := by dsimp [envDC, List.lookup]; exact dl.nlu_IsEndCharMatch
  let PR_dc : Val → List BlockId → Mem → OSState → Prop := PRi_blk
  let PC_dc : Env → List BlockId → Mem → OSState → Prop := PCi_blk
  let AfterIf1 : Env → List BlockId → Mem → OSState → Prop := fun e b m _ =>
    e = envDC ∧ b = [dcB] ∧
    ∃ (dc : BitVec IntKind.i32.bits) (oidx1 kidx1 : Nat) (mb1 : Val),
      LocalIntSlot envDC m "did_consume" (.int .i32) .i32 dc ∧
      OuterLoopState prog m0 gb goff0 glen kb koff0 klen allDC posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m ∧
      (dc.toNat = 0 → oidx_entry ≤ oidx1 ∧ (oidx1 = oidx_entry → pidx_entry < pidx0)) ∧
      (dc.toNat ≠ 0 → oidx_entry < oidx1)
  -- Step 2: `if (key != key_end && !IsEOL(offset, end)) { ... }`
  refine StmtsSpecEx.cons (P1 := AfterIf1) ?_ ?_
  · rcases hs2 with ⟨hf2, htab2, hp2, ho2, hk2, hpp2, hsp2, hpe2, hse2, hpo2, hso2, hpk2, hsk2, hpke2, hske2, hpm2, hmb2⟩
    have hs2_copy : OuterLoopState prog m0 gb goff0 glen kb koff0 klen allDC
        posB endB offB keB mbB keyB pidx0 oidx0 kidx_entry mb0 m2 :=
      ⟨hf2, htab2, hp2, ho2, hk2, hpp2, hsp2, hpe2, hse2, hpo2, hso2, hpk2, hsk2, hpke2, hske2, hpm2, hmb2⟩
    refine StmtSpecEx.ifStmt
      (Pc := fun rv _ m' _ _ =>
        m2.nextBlock ≤ m'.nextBlock ∧ (∀ b, m'.blocks b = m2.blocks b) ∧
        (∃ bc : Bool, Sem.isTruthy rv = some bc) ∧
        (Sem.isTruthy rv = some true → kidx_entry < klen)) ?_ ?_ ?_ ?_
    · refine ExprSpec.logAnd
        (ptrCell_eq_cmp_expr (prog := prog) (ext := ext) (Q := Q) (env := envDC) (blks := [dcB])
          (.inr rfl) hl_key rfl hl_ke rfl hpk2 hpke2 hsk2 hske2)
        (fun _ _ m1 os1 _ ⟨bv, hrv, hrty, hm1, hos1, _⟩ _ => by
          subst hrv hrty hm1 hos1; exact ⟨Nat.le_refl _, fun _ => rfl, ⟨false, rfl⟩, fun h => by cases h⟩)
        (fun _ _ m1 os1 _ ⟨bv, hrv, hrty, hm1, hos1, htr⟩ htrue => by
          subst hrv hrty hm1 hos1
          have hklt : kidx_entry < klen := by
            rw [htr] at htrue
            simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Option.some.injEq] at htrue
            have hne := of_decide_eq_true htrue
            omega
          refine ExprSpec.mono
            (boolNot_exprSpec (isEOL_call_expr pf hn_iseol hl_off hl_end hpo2 hpe2 hso2 hse2)
              (fun _ _ _ _ _ ⟨_, _, _, r, hrv, _, _⟩ => ⟨r.toNat != 0, by simp [hrv, Sem.isTruthy]⟩)) ?_
          rintro rv2 rty2 m' os' _ ⟨_, _, b2, ⟨_, hle', heq', _⟩, hb2, hrv2, _⟩
          subst hrv2
          exact ⟨!b2, by cases b2 <;> simp [Sem.isTruthy, IntKind.bits], hle', heq',
            ⟨!b2, by cases b2 <;> simp [Sem.isTruthy, IntKind.bits]⟩, fun _ => hklt⟩)
        (fun rv _ _ _ _ ⟨_, hrv, hrty, _, _, htr⟩ => by
          subst hrv hrty
          refine ⟨decide (kidx_entry ≠ klen), ?_⟩
          simpa only [beq_iff_eq, reduceCtorEq, ↓reduceIte] using htr)
    · exact fun _ _ _ _ _ ⟨_, _, htr, _⟩ => htr
    · rintro _ _ m3 os3 _ ⟨hle3, heq3, _, hkt3⟩ ht3
      have hklt := hkt3 ht3
      have hdc3 := hdc2.preserve_frameMod (frameMod_of_blocks_eq hle3 heq3) (fun _ _ _ _ => not_false)
      have hs3 := outerLoopState_of_blocks_eq hle3 heq3 hs2_copy
      rcases hs3 with ⟨hf3, htab3, _, _, _, _, _, hpe3, hse3, hpo3, hso3, hpk3, hsk3, _, _, hpm3, hmb3⟩
      have hs3_copy := outerLoopState_of_blocks_eq hle3 heq3 hs2_copy
      have hmatch3 := matchCall_expr (prog := prog) (ext := ext) (Q := Q) (blks := []) (os := os3)
        pf lookupTU_fn_IsMatch
        pf.fn_IsMatch hn_ismatch pf.enum_IsMatch pf.proto_IsMatch rfl rfl rfl rfl
        (IsMatch_vc (hfn_ml := pf.fn_GetMultibyteLength) (hstat_ml := pf.stat_multibyteTable)
          (hnstat_ml := pf.nstat_IMU_ML) (henum_ml := pf.enum_ML) (hproto_ml := pf.proto_GetMultibyteLength)
          (hspec_ml_fn := pf.fn_IsMatchUnchecked) pf.nstat_IM_IMU pf.enum_IMU pf.proto_IsMatchUnchecked
          (lookupDriverSpecs pf ext) rfl)
        hl_off hl_end hl_key hl_mb htab3 hpo3 hpe3 hpk3 hpm3 hso3 hse3 hsk3 hklt hmb3
      refine StmtSpecEx.mono
        (StmtSpecEx.block_cons
          (PNi := fun e b m _ => e = envDC ∧ b = [] ∧
            ∃ (dc : BitVec IntKind.i32.bits) (oidx1 kidx1 : Nat) (mb1 : Val),
              LocalIntSlot envDC m "did_consume" (.int .i32) .i32 dc ∧
              OuterLoopState prog m0 gb goff0 glen kb koff0 klen allDC posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m ∧
              (dc.toNat = 0 → oidx_entry ≤ oidx1 ∧ (oidx1 = oidx_entry → pidx_entry < pidx0)) ∧
              (dc.toNat ≠ 0 → oidx_entry < oidx1))
          (PBi := fun _ _ _ _ => False)
          (PCi := fun _ b m _ => b = [] ∧
            ∃ pidx' oidx' kidx' mb',
              oidx_entry ≤ oidx' ∧ (oidx' = oidx_entry → pidx_entry < pidx') ∧
              OuterLoopState prog m0 gb goff0 glen kb koff0 klen allDC posB endB offB keB mbB keyB pidx' oidx' kidx' mb' m)
          (PRi := fun v b m _ => b = [] ∧
            ∃ r : BitVec IntKind.i32.bits, v = .int .i32 r ∧ LocalFrameMem m0 m allDC)
          ?_)
        (fun e b m' os' ⟨he, hb, e0, b0, m0', hm', he0, hb0, dc, oidx1, kidx1, mb1, hdc_res, hs_res, hz, hnz⟩ => by
          subst he hb hm' he0 hb0
          rw [freeStack_nil]
          exact ⟨rfl, rfl, dc, oidx1, kidx1, mb1, hdc_res, hs_res, hz, hnz⟩)
        (fun _ _ _ _ ⟨_, _, _, _, _, _, hbad⟩ => False.elim hbad)
        (fun e b m' os' ⟨he, hb, e0, b0, m0', hm', hb0, pidx', oidx', kidx', mb', hole', hp', hs'⟩ => by
          subst he hb hm' hb0
          rw [freeStack_nil]
          exact ⟨pidx', oidx', kidx', mb', hnot_dc, hole', hp',
            by simpa [allDC, List.append_assoc] using hs'⟩)
        (fun v b m' os' ⟨hb, b0, m0', hm', hb0, r, hrv, hfm'⟩ => by
          subst hb hm' hb0
          rw [freeStack_nil]
          exact ⟨r, hrv, by simpa [allDC, List.append_assoc] using hfm'⟩)
      -- Inner block of `if (key != key_end && !IsEOL(...))`
      refine StmtsSpecEx.cons
        (P1 := fun e b m4 _ => e = envDC ∧ b = [] ∧
          m3.nextBlock ≤ m4.nextBlock ∧ (∀ b, m4.blocks b = m3.blocks b) ∧ oidx0 < glen)
        (StmtSpecEx.ifStmt
          (Pc := fun rv rty m4 _ _ =>
            rty = .int .i32 ∧ m3.nextBlock ≤ m4.nextBlock ∧ (∀ b, m4.blocks b = m3.blocks b) ∧
            ∃ bm : Bool, rv = .int .i32 (if bm then 0 else 1) ∧ (bm = true → oidx0 < glen))
          (ExprSpec.mono
            (boolNot_exprSpec hmatch3
              (fun _ _ _ _ _ ⟨_, _, _, r, hrv, _, _⟩ => ⟨r.toNat != 0, by simp [hrv, Sem.isTruthy]⟩))
            (by
              rintro rv _ m4 _ _ ⟨v, t, bm, ⟨rfl, hle4, heq4, r, rfl, h01, hlt_o⟩, hb, rfl, rfl⟩
              exact ⟨rfl, hle4, heq4, bm, rfl, fun hbm => by
                have hnz : r.toNat ≠ 0 := by simpa [hbm, Sem.isTruthy] using hb
                exact hlt_o hnz⟩))
          (fun rv1 _ _ _ _ ⟨_, _, _, bm, hrv1, _⟩ => by
            subst hrv1; exact ⟨!bm, by cases bm <;> simp [Sem.isTruthy, IntKind.bits]⟩)
          (fun _ _ m4 _ _ ⟨_, hle4, heq4, _, _, _⟩ _ =>
            StmtSpecEx.mono (StmtSpecEx.continueStmt _ _ _ _ _ _ _ _ _)
              (fun _ _ _ _ h => False.elim h)
              (fun _ _ _ _ h => False.elim h)
              (fun _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ => ⟨rfl, pidx0, oidx0, kidx_entry, mb0,
                hole0, fun _ => hplt0, outerLoopState_of_blocks_eq hle4 heq4 hs3_copy⟩)
              (fun _ _ _ _ h => False.elim h))
          (fun _ _ m4 _ _ ⟨_, hle4, heq4, bm, hrv1, holt4⟩ hf_not => by
            have hbm_t : bm = true := by
              cases bm with
              | true => rfl
              | false => simp [hrv1, Sem.isTruthy, IntKind.bits] at hf_not
            exact ⟨rfl, rfl, hle4, heq4, holt4 hbm_t⟩)) ?_
      rintro _ _ m4 os4 ⟨rfl, rfl, hle4, heq4, holt4⟩
      have hdc4 := hdc3.preserve_frameMod (frameMod_of_blocks_eq hle4 heq4) (fun _ _ _ _ => not_false)
      have hs4 := outerLoopState_of_blocks_eq hle4 heq4 hs3_copy
      -- `did_consume = 1;` via `assign_eq` + `writePlace_int_some` (keeps `LocalFrameMem`!)
      obtain ⟨b_dc, m5, hl_dc', hwp5, hdc5, _⟩ :=
        hdc4.writePlace_int_some prog.tags rfl (v := Sem.ofIntCast .i32 1) (t' := .int .i32) (iv := 1)
          (by simp [Sem.castVal, Sem.ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?]; decide)
      rw [hl_dc] at hl_dc'; cases hl_dc'
      obtain ⟨bs_dc, hbs_dc⟩ := writePlace_writeBytes hwp5
      have hf5 : LocalFrameMem m0 m5 allDC := localFrameMem_of_writePlace hs4.1 (.head _) hwp5
      have hs5 := outerLoopState_of_write_other (.head _) hdc_ne hf5
        (fun b hb => writeBytes_blocks_ne hbs_dc hb) hs4
      refine StmtsSpecEx.cons (P1 := fun e b m' os' => e = envDC ∧ b = [] ∧ m' = m5 ∧ os' = os4)
        (StmtSpecEx.mono (StmtSpecEx.expr (P := fun _ _ m' os' _ => m' = m5 ∧ os' = os4) ?_)
          (fun e b m' os' ⟨he, hb, _, _, _, hm', hos'⟩ => ⟨he, hb, hm', hos'⟩)
          (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)) ?_
      · refine ExprSpec.assign_eq (PureLvalSpec.var hl_dc).to_lval ?_
        rintro b off lty m1 os1 mods1 ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        refine ExprSpec.mono (PureExprSpec.lit _ _ _ _ _ _ _ _ _ 1 .i32 .none .dec none).to_expr ?_
        rintro rv rty m2 os2 mods2 ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
        exact ⟨modSet_conflicts_nil _ _ _, .int .i32 1, m5, hwp5, rfl, rfl⟩
      · rintro _ _ m5' os5' ⟨rfl, rfl, hm5, hos5⟩
        subst m5' os5'
        -- `NextPos(&offset, &key, &multibyte_start);`
        refine StmtsSpecEx.cons
          (P1 := fun e b m6 _ => e = envDC ∧ b = [] ∧
            (∀ b, b ≠ offB → b ≠ keyB → b ≠ mbB → m6.blocks b = m5.blocks b) ∧
            ∃ kidx6 mb6,
              keyMeasure klen kidx6 mb6 < keyMeasure klen kidx_entry mb0 ∧
              OuterLoopState prog m0 gb goff0 glen kb koff0 klen allDC
                posB endB offB keB mbB keyB pidx0 (oidx0 + 1) kidx6 mb6 m6)
          (StmtSpecEx.mono
            (nextPos_call_outer (prog := prog) (ext := ext) pf dl
              (allBlks := allDC)
              (.tail _ (List.mem_append_left _ dl.off_in))
              (.tail _ (List.mem_append_right _ dl.key_in))
              (.tail _ (List.mem_append_left _ dl.mb_in))
              hs5 hn_nextpos hl_off hl_key hl_mb holt4 hklt)
            (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => False.elim h)
            (fun _ _ _ _ h => False.elim h)
            (fun _ _ _ _ h => False.elim h)) ?_
        rintro _ _ m6 os6 ⟨rfl, rfl, heq56, kidx6, mb6, _, hs6⟩
        have heq_dc6 : m6.blocks dcB = m5.blocks dcB :=
          heq56 dcB hdc_ne.2.2.1 hdc_ne.2.2.2.2.2.1 hdc_ne.2.2.2.2.1
        have hdc6' : LocalIntSlot envDC m6 "did_consume" (.int .i32) .i32 1 := by
          rcases hdc5 with ⟨b, blk, hlu, hty, hbm, hrw, hsz, hal, hrd⟩
          rw [hl_dc] at hlu; cases hlu
          exact ⟨dcB, blk, hl_dc, hty, (heq_dc6 ▸ hbm), hrw, hsz, hal,
            by unfold Mem.readBytes at hrd ⊢; rw [heq_dc6]; exact hrd⟩
        refine StmtsSpecEx.singleton (StmtSpecEx.mono (innerWhile_stmtSpec pf dl
          ⟨hdc_ne.2.2.1, hdc_ne.2.2.2.2.2.1, hdc_ne.2.2.2.2.1⟩ hdc6' hs6
          (fun v b m _ => b = [] ∧ ∃ r : BitVec IntKind.i32.bits, v = .int .i32 r ∧ LocalFrameMem m0 m allDC)
          (fun m' _ hf' => ⟨rfl, _, rfl, hf'⟩)) ?_ ?_ ?_ ?_)
        · rintro _ _ m7 _ ⟨rfl, rfl, hdc7, oidx7, kidx7, mb7, ho67, hs7⟩
          exact ⟨rfl, rfl, 1, oidx7, kidx7, mb7, hdc7, hs7,
            fun h => by simp [IntKind.bits] at h, fun _ => by omega⟩
        · intro _ _ _ _ h; exact False.elim h
        · intro _ _ _ _ h; exact False.elim h
        · intro _ _ _ _ h; exact h
    · rintro _ _ m3 _ _ ⟨hle3, heq3, _, _⟩ _
      have hdc3 := hdc2.preserve_frameMod (frameMod_of_blocks_eq hle3 heq3) (fun _ _ _ _ => not_false)
      have hs3 := outerLoopState_of_blocks_eq hle3 heq3 hs2_copy
      exact ⟨rfl, rfl, 0, oidx0, kidx_entry, mb0, hdc3, hs3,
        fun _ => ⟨hole0, fun _ => hplt0⟩, fun h => absurd rfl h⟩
  -- Step 3: `if (key == key_end) { ... }`
  rintro _ _ mA osA ⟨rfl, rfl, dc, oidx1, kidx1, mb1, hdcA, hsA, hcond0, hcond1⟩
  let AfterIf2 : Env → List BlockId → Mem → OSState → Prop := fun e b m _ =>
    e = envDC ∧ b = [dcB] ∧ kidx1 < klen ∧
    LocalIntSlot envDC m "did_consume" (.int .i32) .i32 dc ∧
    OuterLoopState prog m0 gb goff0 glen kb koff0 klen allDC posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m
  refine StmtsSpecEx.cons (P1 := AfterIf2) ?_ ?_
  · have hsA_copy := hsA
    rcases hsA with ⟨hfA, htabA, hpA, hoA, hkA, hppA, hspA, hpeA, hseA, hpoA, hsoA, hpkA, hskA, hpkeA, hskeA, hpmA, hmbA⟩
    refine StmtSpecEx.ifStmt
      (ptrCell_eq_cmp_expr (prog := prog) (ext := ext) (Q := Q) (env := envDC) (blks := [dcB])
        (.inl rfl) hl_key rfl hl_ke rfl hpkA hpkeA hskA hskeA)
      (fun rv _ _ _ _ ⟨bv, hrv, hrty, _, _, htr⟩ => by
        subst hrv hrty; exact ⟨decide (kidx1 = klen), by simpa using htr⟩)
      (fun _ _ m_ht os_ht _ ⟨bv, hrv, hrty, hm_ht, hos_ht, htr⟩ ht => by
        subst hrv hrty m_ht os_ht
        have hk_eq : kidx1 = klen := by
          rw [htr] at ht
          simp only [beq_iff_eq, ↓reduceIte, Option.some.injEq] at ht
          exact of_decide_eq_true ht
        refine StmtSpecEx.mono
          (StmtSpecEx.block_cons
            (PNi := fun _ _ _ _ => False) (PBi := fun _ _ _ _ => False)
            (PCi := fun _ b m _ => ∃ rvB, b = [rvB] ∧
              (∀ c ∈ [rvB], c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb) ∧
              dc.toNat = 0 ∧
              OuterLoopState prog m0 gb goff0 glen kb koff0 klen (rvB :: allDC)
                posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m)
            (PRi := fun v b m _ => ∃ rvB r, b = [rvB] ∧ v = .int .i32 r ∧
              (∀ c ∈ [rvB], c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb) ∧
              LocalFrameMem m0 m (rvB :: allDC))
            ?_)
          (fun _ _ _ _ ⟨_, _, _, _, _, _, h⟩ => False.elim h)
          (fun _ _ _ _ ⟨_, _, _, _, _, _, h⟩ => False.elim h)
          (fun e b m_c os_c ⟨he, hb, e0, b0, m0', hm', rvB, hb0, hnot_rv, hz_dc, hs_c⟩ => by
            subst he hb hm' hb0
            exact ⟨pidx0, oidx1, kidx1, mb1, hnot_dc,
              (hcond0 hz_dc).1, (hcond0 hz_dc).2,
              by simpa [allDC, List.append_assoc] using outerLoopState_freeStack_sub hnot_rv hs_c⟩)
          (fun v b m_c os_c ⟨hb, b0, m0', hm', rvB, r, hb0, hrv, hnot_rv, hfm'⟩ => by
            subst hb hm' hb0
            exact ⟨r, hrv, by simpa [allDC, List.append_assoc] using hfm'.freeStack_sub⟩)
        -- Inside `if (key == key_end) { int return_value; ... }`
        let AfterRV : Env → List BlockId → Mem → OSState → Prop := fun e b m _ =>
          ∃ rvB, e = ("return_value", rvB, .int .i32) :: envDC ∧ b = [rvB] ∧
            rvB ≠ dcB ∧ IntCell m (.ptr rvB 0) rvB 0 ∧
            LocalIntSlot (("return_value", rvB, .int .i32) :: envDC) m "did_consume" (.int .i32) .i32 dc ∧
            OuterLoopState prog m0 gb goff0 glen kb koff0 klen (rvB :: allDC)
              posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m ∧
            (∀ c ∈ [rvB], c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb)
        refine StmtsSpecEx.cons (P1 := AfterRV) ?_ ?_
        · refine StmtSpecEx.decl (StmtSpecEx.decls_none rfl rfl
            (by rw [sizeofTy_int, ptrDiffLimit_val]; decide) (by rw [alignofTy_int]; decide) ?_)
          intro base rvB m_rv hba halloc
          have hbid : rvB = mA.nextBlock := (congrArg Prod.fst halloc).symm
          have hsz_i32 : max 1 (C99.sizeofTy prog.tags (.int .i32)) < ptrDiffLimit := by
            rw [sizeofTy_int, ptrDiffLimit_val]; decide
          have hal_i32 : 0 < max 1 (C99.alignofTy prog.tags (.int .i32)) := by
            rw [alignofTy_int]; decide
          have hm_rv : m_rv = (mA.alloc (max 1 (C99.sizeofTy prog.tags (.int .i32)))
              (max 1 (C99.alignofTy prog.tags (.int .i32))) .rw .stack base (fun _ => .undef)
              hsz_i32 hal_i32 hba).2 := (congrArg Prod.snd halloc).symm
          let envRV := ("return_value", rvB, .int .i32) :: envDC
          have hrv_cell : IntCell m_rv (.ptr rvB 0) rvB 0 := by
            have hbm : m_rv.blocks rvB = some ⟨max 1 (C99.sizeofTy prog.tags (.int .i32)),
                max 1 (C99.alignofTy prog.tags (.int .i32)), .rw, .stack, base, fun _ => .undef,
                hsz_i32, hal_i32, hba⟩ := by
              rw [hm_rv, hbid]; exact alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
            refine ⟨_, rfl, hbm, rfl,
              (by unfold Mem.inBounds; simp [Int64.toInt_zero]; decide),
              (by
                unfold Mem.isAligned
                have hba4 : base.toNat % 4 = 0 := by
                  have : max 1 (alignofTy prog.tags (.int .i32)) = 4 := by rw [alignofTy_int]; decide
                  rwa [this] at hba
                simpa [Int64.toInt_zero] using hba4)⟩
          have hagree : ∀ b, b < mA.nextBlock → m_rv.blocks b = mA.blocks b := fun b hlt => by
            have hne : b ≠ rvB := by subst hbid; exact Nat.ne_of_lt hlt
            rw [hm_rv, alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (by subst hbid; exact hne)]
          have hf_rv : LocalFrameMem m0 m_rv (rvB :: allDC) := hfA.alloc_stack halloc
          have hs_rv : OuterLoopState prog m0 gb goff0 glen kb koff0 klen (rvB :: allDC)
              posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m_rv :=
            outerLoopState_of_below_nextBlock hsA_copy hf_rv hagree
          have hrv_lt : ∀ b ∈ allDC, b < rvB := fun b hb => by
            obtain ⟨_, blk, hbm, _⟩ := hfA.2.2.2.1 b hb
            subst hbid; exact lt_nextBlock_of_some hbm
          have hrv_dc : rvB ≠ dcB := (Nat.ne_of_lt (hrv_lt dcB (.head _))).symm
          have hl_dc_rv : envRV.lookup "did_consume" = some (dcB, .int .i32) := by
            dsimp [envRV, List.lookup]; exact hl_dc
          have hdc_rv : LocalIntSlot envRV m_rv "did_consume" (.int .i32) .i32 dc :=
            localIntSlot_of_blocks_ne hl_dc_rv hrv_dc.symm
              (fun b hb => by rw [hm_rv, alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (by rw [← hbid]; exact hb)])
              hdcA
          have hnot_rv : ∀ c ∈ [rvB],
              c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb := by
            intro c hc; simp only [List.mem_singleton] at hc; subst hc
            refine ⟨(Nat.ne_of_lt (hrv_lt posB (.tail _ (List.mem_append_left _ dl.pos_in)))).symm,
              (Nat.ne_of_lt (hrv_lt endB (.tail _ (List.mem_append_left _ dl.end_in)))).symm,
              (Nat.ne_of_lt (hrv_lt offB (.tail _ (List.mem_append_left _ dl.off_in)))).symm,
              (Nat.ne_of_lt (hrv_lt keB (.tail _ (List.mem_append_left _ dl.ke_in)))).symm,
              (Nat.ne_of_lt (hrv_lt mbB (.tail _ (List.mem_append_left _ dl.mb_in)))).symm,
              (Nat.ne_of_lt (hrv_lt keyB (.tail _ (List.mem_append_right _ dl.key_in)))).symm,
              (by rw [hbid]; exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le dl.gb_lt hfA.1)).symm),
              (by rw [hbid]; exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le dl.kb_lt hfA.1)).symm)⟩
          exact StmtSpecEx.mono (StmtSpecEx.decls_nil _ _ _ _ envRV [rvB] m_rv osA _)
            (fun e b m' os' ⟨he, hb, hm', hos'⟩ => by
              subst he hb hm' hos'
              exact ⟨rvB, rfl, rfl, hrv_dc, hrv_cell, hdc_rv, hs_rv, hnot_rv⟩)
            (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        rintro _ _ m_rv _ ⟨rvB, rfl, rfl, hrv_dc, hrv_cell, hdc_rv, hs_rv, hnot_rv⟩
        let envRV := ("return_value", rvB, .int .i32) :: envDC
        let allRV := rvB :: allDC
        have hl_rv : envRV.lookup "return_value" = some (rvB, .int .i32) := by rfl
        have hl_dc_rv : envRV.lookup "did_consume" = some (dcB, .int .i32) := by
          dsimp [envRV, List.lookup]; exact hl_dc
        have hl_off_rv : envRV.lookup "offset" = some (offB, .ptr (.const_ (.int .u8))) := by
          dsimp [envRV, List.lookup]; exact hl_off
        have hl_end_rv : envRV.lookup "end" = some (endB, .ptr (.const_ (.int .u8))) := by
          dsimp [envRV, List.lookup]; exact hl_end
        have hl_mb_rv : envRV.lookup "multibyte_start" = some (mbB, .ptr (.const_ (.int .i8))) := by
          dsimp [envRV, List.lookup]; exact hl_mb
        have hn_grv_rv : envRV.lookup "GetReturnValue" = none := by
          dsimp [envRV, List.lookup]; exact hn_grv
        have hrv_ne := hnot_rv rvB (.head _)
        rcases hs_rv with ⟨hf_rv, _, _, _, _, _, _, hpe_rv, hse_rv, hpo_rv, hso_rv, _, _, _, _, hpm_rv, hmb_rv⟩
        have hs_rv_copy : OuterLoopState prog m0 gb goff0 glen kb koff0 klen allRV
            posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m_rv :=
          ⟨hf_rv, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hpe_rv, hse_rv, hpo_rv, hso_rv, ‹_›, ‹_›, ‹_›, ‹_›, hpm_rv, hmb_rv⟩
        refine StmtsSpecEx.cons (P1 := fun e b m _ =>
          e = envRV ∧ b = [rvB] ∧
          LocalIntSlot envRV m "did_consume" (.int .i32) .i32 dc ∧
          OuterLoopState prog m0 gb goff0 glen kb koff0 klen allRV posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m)
          ?_ ?_
        · refine StmtSpecEx.ifStmt
            (getReturnValue_call_expr pf (.head _) hf_rv hn_grv_rv hl_off_rv hl_end_rv hl_mb_rv hl_rv
              hpo_rv hpe_rv hpm_rv hso_rv hse_rv hmb_rv hrv_cell)
            (fun rv _ _ _ _ ⟨_, _, _, r, hrv, _, _⟩ => by
              subst hrv; exact ⟨r.toNat != 0, by simp [Sem.isTruthy]⟩)
            (fun rv _ m_ret _ _ ⟨_, hf_ret, _, r, hrv, _, hrd_val⟩ ht => by
              have hnz : r.toNat ≠ 0 := by simpa [hrv, Sem.isTruthy] using ht
              obtain ⟨val, hval_rd⟩ := hrd_val hnz
              have hread_rv : Sem.readPlace prog.tags m_ret [] .rval rvB 0 (.int .i32) =
                  some (.rval (.int .i32 val) (.int .i32)) := by
                unfold Sem.readPlace
                dsimp only
                simp only [CTy.unqual, modSet_conflicts_nil, Bool.not_false, guard_true,
                  hval_rd, Option.map_some, CTy.decay, bind, Option.bind]
              have hcast_rv : Sem.castVal m_ret (.int .i32) (.int .i32 val) = some (.int .i32 val) := by
                simp only [Sem.castVal, Sem.ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?,
                  Bool.false_eq_true, ↓reduceIte, IntKind.signed, Option.some.injEq, Val.int.injEq,
                  heq_eq_eq, true_and]
                exact BitVec.ofInt_toInt
              refine StmtSpecEx.mono
                (StmtSpecEx.returnStmt_some rfl (PureExprSpec.var_readPlace hl_rv hread_rv).to_expr
                  (PR := fun v b m _ => ∃ rvB r, b = [rvB] ∧ v = .int .i32 r ∧
                    (∀ c ∈ [rvB], c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb) ∧
                    LocalFrameMem m0 m (rvB :: allDC))
                  (fun _ _ m'' os'' _ ⟨⟨hv, _⟩, hm'', _, _⟩ => by
                    subst hv hm''
                    exact ⟨.int .i32 val, hcast_rv, rvB, val, rfl, rfl, hnot_rv, hf_ret⟩))
                (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
                (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => h))
            (fun _ _ m_ret _ _ ⟨_, hf_ret, hne_rv, _⟩ _ => by
              have hdc_ret := localIntSlot_of_blocks_ne hl_dc_rv hrv_dc.symm hne_rv hdc_rv
              have hs_ret := outerLoopState_of_write_other (.head _) hrv_ne hf_ret hne_rv hs_rv_copy
              exact ⟨rfl, rfl, hdc_ret, hs_ret⟩)
        · rintro _ _ m_ret _ ⟨rfl, rfl, hdc_ret, hs_ret⟩
          refine StmtsSpecEx.mono (didConsume_check_stmts hdc_ret
            (PR := fun v b m _ => ∃ rvB' r, b = [rvB'] ∧ v = .int .i32 r ∧
              (∀ c ∈ [rvB'], c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb) ∧
              LocalFrameMem m0 m (rvB' :: allDC))
            (PC := fun e b m _ => ∃ rvB', b = [rvB'] ∧
              (∀ c ∈ [rvB'], c ≠ posB ∧ c ≠ endB ∧ c ≠ offB ∧ c ≠ keB ∧ c ≠ mbB ∧ c ≠ keyB ∧ c ≠ gb ∧ c ≠ kb) ∧
              dc.toNat = 0 ∧
              OuterLoopState prog m0 gb goff0 glen kb koff0 klen (rvB' :: allDC) posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m)
            (fun _ => ⟨rvB, _, rfl, rfl, hnot_rv, hs_ret.1⟩)
            (fun hz => ⟨rvB, rfl, hnot_rv, hz, hs_ret⟩))
            (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h))
      (fun _ _ m_hf os_hf _ ⟨bv, hrv, hrty, hm_hf, hos_hf, htr⟩ hf => by
        subst hrv hrty m_hf os_hf
        have hk_ne : kidx1 ≠ klen := by
          rw [htr] at hf
          simp only [beq_iff_eq, ↓reduceIte, Option.some.injEq] at hf
          exact of_decide_eq_false hf
        exact ⟨rfl, rfl, by have := hsA_copy.2.2.2.2.1; omega, hdcA, hsA_copy⟩)
  -- Step 4: `if (!IsEndCharMatch(...)) { if (did_consume) return -1; continue; }`
  -- Step 5 & 6: `NextPos(...); pos = offset;`
  rintro _ _ mB oB ⟨rfl, rfl, hkB_lt, hdcB, hsB⟩
  have hsB_copy := hsB
  rcases hsB with ⟨hfB, htabB, _, _, _, _, _, hpeB, hseB, hpoB, hsoB, hpkB, hskB, _, _, hpmB, hmbB⟩
  have hiecm_expr := matchCall_expr (prog := prog) (ext := ext) (Q := Q) (blks := [dcB]) (os := oB)
    pf lookupTU_fn_IsEndCharMatch
    pf.fn_IsEndCharMatch hn_iecm pf.enum_IsEndCharMatch pf.proto_IsEndCharMatch rfl rfl rfl rfl
    (IsEndCharMatch_vc (hfn_ml := pf.fn_GetMultibyteLength) (hstat_ml := pf.stat_multibyteTable)
      (hnstat_ml := pf.nstat_IMU_ML) (henum_ml := pf.enum_ML) (hproto_ml := pf.proto_GetMultibyteLength)
      (hspec_ml_fn := pf.fn_IsMatchUnchecked) pf.nstat_IECM_IMU pf.enum_IMU pf.proto_IsMatchUnchecked
      (lookupDriverSpecs pf ext) rfl)
    hl_off hl_end hl_key hl_mb htabB hpoB hpeB hpkB hpmB hsoB hseB hskB hkB_lt hmbB
  refine StmtsSpecEx.cons (P1 := fun e b m _ =>
      e = envDC ∧ b = [dcB] ∧ oidx1 < glen ∧ kidx1 < klen ∧
      OuterLoopState prog m0 gb goff0 glen kb koff0 klen allDC posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m)
    ?_ ?_
  · refine StmtSpecEx.ifStmt
      (Pc := fun rv rty mC _ _ =>
        rty = .int .i32 ∧ mB.nextBlock ≤ mC.nextBlock ∧ (∀ b, mC.blocks b = mB.blocks b) ∧
        ∃ bm : Bool, rv = .int .i32 (if bm then 0 else 1) ∧ (bm = true → oidx1 < glen))
      (ExprSpec.mono
        (boolNot_exprSpec hiecm_expr
          (fun _ _ _ _ _ ⟨_, _, _, r, hrv, _, _⟩ => ⟨r.toNat != 0, by simp [hrv, Sem.isTruthy]⟩))
        (by
          rintro rv _ mC _ _ ⟨v, t, bm, ⟨rfl, hleC, heqC, r, rfl, h01, hlt_o⟩, hb, rfl, rfl⟩
          exact ⟨rfl, hleC, heqC, bm, rfl, fun hbm => by
            have hnz : r.toNat ≠ 0 := by simpa [hbm, Sem.isTruthy] using hb
            exact hlt_o hnz⟩))
      (fun rv1 _ _ _ _ ⟨_, _, _, bm, hrv1, _⟩ => by
        subst hrv1; exact ⟨!bm, by cases bm <;> simp [Sem.isTruthy, IntKind.bits]⟩)
      (fun _ _ mC _ _ ⟨_, hleC, heqC, _, _, _⟩ _ => by
        have hdcC := hdcB.preserve_frameMod (frameMod_of_blocks_eq hleC heqC) (fun _ _ _ _ => not_false)
        have hsC := outerLoopState_of_blocks_eq hleC heqC hsB_copy
        refine StmtSpecEx.mono
          (StmtSpecEx.block_cons
            (PNi := fun _ _ _ _ => False) (PBi := fun _ _ _ _ => False)
            (PCi := fun _ b m _ => b = [] ∧
              dc.toNat = 0 ∧
              OuterLoopState prog m0 gb goff0 glen kb koff0 klen allDC posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m)
            (PRi := fun v b m _ => b = [] ∧
              ∃ r : BitVec IntKind.i32.bits, v = .int .i32 r ∧ LocalFrameMem m0 m allDC)
            (didConsume_check_stmts hdcC
              (PR := fun v b m _ => b = [] ∧ ∃ r : BitVec IntKind.i32.bits, v = .int .i32 r ∧ LocalFrameMem m0 m allDC)
              (PC := fun e b m _ => b = [] ∧ dc.toNat = 0 ∧
                OuterLoopState prog m0 gb goff0 glen kb koff0 klen allDC posB endB offB keB mbB keyB pidx0 oidx1 kidx1 mb1 m)
              (fun _ => ⟨rfl, _, rfl, hsC.1⟩)
              (fun hz => ⟨rfl, hz, hsC⟩)))
          (fun _ _ _ _ ⟨_, _, _, _, _, _, h⟩ => False.elim h)
          (fun _ _ _ _ ⟨_, _, _, _, _, _, h⟩ => False.elim h)
          (fun e b m' os' ⟨he, hb, e0, b0, m0', hm', hb0, hz, hs'⟩ => by
            subst he hb hm' hb0
            rw [freeStack_nil]
            exact ⟨pidx0, oidx1, kidx1, mb1, hnot_dc, (hcond0 hz).1, (hcond0 hz).2,
              by simpa [allDC, List.append_assoc] using hs'⟩)
          (fun v b m' os' ⟨hb, b0, m0', hm', hb0, r, hrv, hfm'⟩ => by
            subst hb hm' hb0
            rw [freeStack_nil]
            exact ⟨r, hrv, by simpa [allDC, List.append_assoc] using hfm'⟩))
      (fun _ _ mC _ _ ⟨_, hleC, heqC, bm, hrv1, holtC⟩ hf_not => by
        have hbm_t : bm = true := by
          cases bm with
          | true => rfl
          | false => simp [hrv1, Sem.isTruthy, IntKind.bits] at hf_not
        exact ⟨rfl, rfl, holtC hbm_t, hkB_lt, outerLoopState_of_blocks_eq hleC heqC hsB_copy⟩)
  · rintro _ _ mC _ ⟨rfl, rfl, holtC, hkC, hsC⟩
    refine StmtsSpecEx.cons
      (P1 := fun e b mD _ => e = envDC ∧ b = [dcB] ∧
        (∀ b, b ≠ offB → b ≠ keyB → b ≠ mbB → mD.blocks b = mC.blocks b) ∧
        ∃ kidxD mbD,
          keyMeasure klen kidxD mbD < keyMeasure klen kidx1 mb1 ∧
          OuterLoopState prog m0 gb goff0 glen kb koff0 klen allDC
            posB endB offB keB mbB keyB pidx0 (oidx1 + 1) kidxD mbD mD)
      (StmtSpecEx.mono
        (nextPos_call_outer (prog := prog) (ext := ext) pf dl
          (allBlks := allDC)
          (.tail _ (List.mem_append_left _ dl.off_in))
          (.tail _ (List.mem_append_right _ dl.key_in))
          (.tail _ (List.mem_append_left _ dl.mb_in))
          hsC hn_nextpos hl_off hl_key hl_mb holtC hkC)
        (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h)) ?_
    rintro _ _ mD _ ⟨rfl, rfl, heqCD, kidxD, mbD, _, hsD⟩
    have hoidx_inc : oidx_entry < oidx1 + 1 := by
      by_cases hz : dc.toNat = 0
      · have := (hcond0 hz).1; omega
      · have := hcond1 hz; omega
    have hsD_copy := hsD
    rcases hsD with ⟨hfD, htabD, hpD, hoD, hkD, hppD, hspD, hpeD, hseD, hpoD, hsoD, hpkD, hskD, hpkeD, hskeD, hpmD, hmbD⟩
    have hvt_off : ValScalarTyped (.ptr (.const_ (.int .u8)))
        (.ptr gb (Int64.ofInt (goff0.toInt + ↑(oidx1 + 1)))) := Or.inr ⟨gb, _, rfl⟩
    refine StmtsSpecEx.singleton (StmtSpecEx.mono (StmtSpecEx.expr
      (assign_ptrCell_var hl_pos rfl hl_off ⟨_, hppD⟩ hpoD hvt_off)) ?_ ?_ ?_ ?_)
    · rintro _ _ mE _ ⟨rfl, rfl, _, _, _, rfl, rfl, rfl, mwr, hwr, rfl, hnbE, hneE, hppE⟩
      have heq_ch : ∀ b, b ∉ [posB] → mE.blocks b = mD.blocks b := fun b hb =>
        hneE b (fun he => hb (List.mem_singleton.mpr he))
      have hpos_in : posB ∈ allDC := .tail _ (List.mem_append_left _ dl.pos_in)
      have hsub : ∀ b ∈ [posB], b ∈ allDC := fun b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact hpos_in
      have hfE : LocalFrameMem m0 mE allDC :=
        localFrameMem_of_kindPreserved hfD (KindPreserved.of_writeVal hwr) (hnbE ▸ Nat.le_refl _)
          heq_ch hsub
      have htabE := multibyteTable_of_stack_changes hfD htabD heq_ch hsub
      have hgb_eq : mE.blocks gb = mD.blocks gb :=
        hneE gb (dl.stack_ne_buf hfD hpos_in (.inl rfl))
      have hkb_eq : mE.blocks kb = mD.blocks kb :=
        hneE kb (dl.stack_ne_buf hfD hpos_in (.inr rfl))
      refine ⟨oidx1 + 1, oidx1 + 1, kidxD, mbD, hoidx_inc, hnot_dc,
        hfE, htabE, hoD, hoD, hkD,
        hppE, slicePtr_mono hgb_eq hsoD,
        hpeD.of_blocks_eq (hneE endB dl.pos_ne_end.symm), slicePtr_mono hgb_eq hseD,
        hpoD.of_blocks_eq (hneE offB dl.pos_ne_off.symm), slicePtr_mono hgb_eq hsoD,
        hpkD.of_blocks_eq (hneE keyB dl.pos_ne_key.symm), slicePtr_mono hkb_eq hskD,
        hpkeD.of_blocks_eq (hneE keB dl.pos_ne_ke.symm), slicePtr_mono hkb_eq hskeD,
        hpmD.of_blocks_eq (hneE mbB dl.pos_ne_mb.symm), ?_⟩
      rcases hmbD with rfl | ⟨mbidx, hmbi, rfl, hspmb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨mbidx, hmbi, rfl, slicePtr_mono hkb_eq hspmb⟩
    · intro _ _ _ _ h; exact False.elim h
    · intro _ _ _ _ h; exact False.elim h
    · intro _ _ _ _ h; exact False.elim h

/-- Postcondition exported by `LookupStringInFixedSet_safe`: read-only frame preservation and 32-bit `int` result. -/
def LookupStringInFixedSetPost (m : Mem) (rv : Val) (m' : Mem) : Prop :=
  ROExt m m' ∧ ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r

private theorem localFrameMem_roExt_freeStack {m0 m : Mem} {drop : List BlockId}
    (hf : LocalFrameMem m0 m drop) : ROExt m0 (m.freeStack drop) :=
  LocalFrameMem.to_roExt (LocalFrameMem.freeStack_sub (drop := drop) (keep := []) (by simpa using hf))

private theorem bufSlice_mono {m m' : Mem} {b : BlockId} {off0 : Int64} {len : Nat}
    (heq : m'.blocks b = m.blocks b) (h : BufSlice m b off0 len) : BufSlice m' b off0 len := by
  rcases h with ⟨blk, hbm, hin, hbytes⟩
  exact ⟨blk, heq.trans hbm, hin, hbytes⟩

private theorem multibyteTable_of_below {tags : TypeEnv} {baseEnv : Env} {m0 m' : Mem}
    (htab : MultibyteTableReady tags m0 baseEnv)
    (heq : ∀ b, b < m0.nextBlock → m'.blocks b = m0.blocks b) :
    MultibyteTableReady tags m' baseEnv := by
  rcases htab with ⟨bt, tblk, hlu, hbm, hperm, hkind, hsz, hent⟩
  have hlt : bt < m0.nextBlock := lt_nextBlock_of_some hbm
  have hmeq : m'.blocks bt = some tblk := (heq bt hlt).trans hbm
  refine ⟨bt, tblk, hlu, hmeq, hperm, hkind, hsz, fun idx hi => ?_⟩
  obtain ⟨bv, hrd, hrng⟩ := hent idx hi
  exact ⟨bv, (readVal_of_blocks_eq (heq bt hlt)).symm ▸ hrd, hrng⟩

private theorem pushParam_ptr {tags : TypeEnv} {m m' : Mem}
    {sz al : Nat} {ba : UInt64} {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : ba.toNat % al = 0}
    {ty el : CTy} {v : Val}
    (hsz_eq : sz = max 1 (sizeofTy tags ty)) (hal_eq : al = max 1 (alignofTy tags ty))
    (hty : ty.unqual = .ptr el) (hvt : ValScalarTyped (.ptr el) v)
    (hwr : Sem.writeVal (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2
      m.nextBlock 0 ty.stripConst v = some m') :
    m'.nextBlock = m.nextBlock + 1 ∧
    (∀ b, b < m.nextBlock → m'.blocks b = m.blocks b) ∧
    PtrCell tags m' (.ptr m.nextBlock 0) m.nextBlock 0 ty v := by
  let m1 := (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2
  have hbm1 : m1.blocks m.nextBlock = some ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ :=
    alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have hsz8 : sz = 8 := by rw [hsz_eq, ← sizeofTy_unqual, hty, sizeofTy_ptr]; decide
  have hal8 : al = 8 := by rw [hal_eq, ← alignofTy_unqual, hty, alignofTy_ptr]; decide
  have hin : Mem.inBounds ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ 0 8 = true := by
    unfold Mem.inBounds; simp [Int64.toInt_zero]; omega
  have hal_blk : Mem.isAligned ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ 0 8 = true := by
    unfold Mem.isAligned; simp [Int64.toInt_zero]; rw [← hal8]; exact hba
  have hsz_t : sizeofTy tags ty.stripConst = 8 := by
    rw [← sizeofTy_unqual, stripConst_unqual, hty, sizeofTy_ptr]
  have hal_t : alignofTy tags ty.stripConst = 8 := by
    rw [← alignofTy_unqual, stripConst_unqual, hty, alignofTy_ptr]
  have hvt_s : ValScalarTyped ty.stripConst v := by
    unfold ValScalarTyped; rw [stripConst_unqual, hty]; exact hvt
  obtain ⟨_, hwr', _, hrd'⟩ := writeVal_scalar_some (stripConst_isConst ty) hbm1 rfl
    (hsz_t ▸ hin) (hal_t ▸ hal_blk) hvt_s
  rw [hwr] at hwr'; cases hwr'
  obtain ⟨_, _, hm'eq⟩ := writeVal_blocks_eq hbm1 hwr
  have hrd_ty : Sem.readVal tags m' m.nextBlock 0 ty = some v := by
    unfold Sem.readVal at hrd' ⊢
    rwa [stripConst_unqual] at hrd'
  refine ⟨(writeVal_nextBlock hwr).trans (alloc_snd_nextBlock _ _ _ _ _ _ _ _ _ _),
    fun b hb => (writeVal_blocks_ne hwr (Nat.ne_of_lt hb)).trans
      (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt hb)),
    rfl, _, hm'eq, rfl, hin, hal_blk, hrd_ty⟩

private theorem pushParam_u64 {tags : TypeEnv} {m m' : Mem}
    {sz al : Nat} {ba : UInt64} {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : ba.toNat % al = 0}
    {ty : CTy} {v : BitVec IntKind.u64.bits}
    (hsz_eq : sz = max 1 (sizeofTy tags ty)) (hal_eq : al = max 1 (alignofTy tags ty))
    (hty : ty.unqual = .int .u64)
    (hwr : Sem.writeVal (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2
      m.nextBlock 0 ty.stripConst (.int .u64 v) = some m') :
    m'.nextBlock = m.nextBlock + 1 ∧
    (∀ b, b < m.nextBlock → m'.blocks b = m.blocks b) ∧
    Sem.readVal tags m' m.nextBlock 0 ty = some (.int .u64 v) := by
  let m1 := (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2
  have hbm1 : m1.blocks m.nextBlock = some ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ :=
    alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have hsz8 : sz = 8 := by rw [hsz_eq, ← sizeofTy_unqual, hty, sizeofTy_int]; decide
  have hal8 : al = 8 := by rw [hal_eq, ← alignofTy_unqual, hty, alignofTy_int]; decide
  have hin : Mem.inBounds ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ 0 8 = true := by
    unfold Mem.inBounds; simp [Int64.toInt_zero]; omega
  have hal_blk : Mem.isAligned ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ 0 8 = true := by
    unfold Mem.isAligned; simp [Int64.toInt_zero]; rw [← hal8]; exact hba
  have hsz_t : sizeofTy tags ty.stripConst = 8 := by
    rw [← sizeofTy_unqual, stripConst_unqual, hty, sizeofTy_int]; rfl
  have hal_t : alignofTy tags ty.stripConst = 8 := by
    rw [← alignofTy_unqual, stripConst_unqual, hty, alignofTy_int]; rfl
  have hvt_s : ValScalarTyped ty.stripConst (.int .u64 v) := by
    unfold ValScalarTyped; rw [stripConst_unqual, hty]; exact ⟨v, rfl⟩
  obtain ⟨_, hwr', _, hrd'⟩ := writeVal_scalar_some (stripConst_isConst ty) hbm1 rfl
    (hsz_t ▸ hin) (hal_t ▸ hal_blk) hvt_s
  rw [hwr] at hwr'; cases hwr'
  have hrd_ty : Sem.readVal tags m' m.nextBlock 0 ty = some (.int .u64 v) := by
    unfold Sem.readVal at hrd' ⊢
    rwa [stripConst_unqual] at hrd'
  exact ⟨(writeVal_nextBlock hwr).trans (alloc_snd_nextBlock _ _ _ _ _ _ _ _ _ _),
    fun b hb => (writeVal_blocks_ne hwr (Nat.ne_of_lt hb)).trans
      (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt hb)),
    hrd_ty⟩

private theorem alloc_nullPtrCell_of_writePlace_zero {tags : TypeEnv} {m m1 m2 : Mem}
    {sz al : Nat} {ba : UInt64} {h1 : sz < ptrDiffLimit} {h2 : 0 < al} {h3 : ba.toNat % al = 0}
    {ty el : CTy} {r : ExprRes} {vty : CTy}
    (hty : ty.unqual = .ptr el) (hsz : 8 ≤ sz) (hal : al = 8)
    (hm1 : m1 = (m.alloc sz al .rw .stack ba (fun _ => .undef) h1 h2 h3).2)
    (hwp : Sem.writePlace tags m1 m.nextBlock 0 ty.stripConst (.rval (.int .i32 0) vty) = some (r, m2)) :
    PtrCell tags m2 (.ptr m.nextBlock 0) m.nextBlock 0 ty .null := by
  subst hm1
  have hbm1 : (m.alloc sz al .rw .stack ba (fun _ => .undef) h1 h2 h3).2.blocks m.nextBlock =
      some ⟨sz, al, .rw, .stack, ba, fun _ => .undef, h1, h2, h3⟩ := alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have hin : Mem.inBounds ⟨sz, al, .rw, .stack, ba, fun _ => .undef, h1, h2, h3⟩ 0 8 = true := by
    unfold Mem.inBounds; simp [Int64.toInt_zero]; omega
  have hal_blk : Mem.isAligned ⟨sz, al, .rw, .stack, ba, fun _ => .undef, h1, h2, h3⟩ 0 8 = true := by
    unfold Mem.isAligned; simp [Int64.toInt_zero]; subst hal; exact h3
  unfold Sem.writePlace at hwp
  have hnc : ty.stripConst.isConst = false := stripConst_isConst ty
  have hcast : Sem.castVal (m.alloc sz al .rw .stack ba (fun _ => .undef) h1 h2 h3).2
      ty.stripConst (.int .i32 0) = some .null := by
    unfold Sem.castVal; rw [stripConst_unqual, hty]; rfl
  simp only [stripConst_unqual, hty, hcast, bind, Option.bind] at hwp
  cases hw : Sem.writeVal (m.alloc sz al .rw .stack ba (fun _ => .undef) h1 h2 h3).2
      m.nextBlock 0 ty.stripConst .null with
  | none => simp [hw] at hwp
  | some m2' =>
    simp only [hw, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hwp
    rcases hwp with ⟨_, rfl⟩
    have hsz_t : sizeofTy tags ty.stripConst = 8 := by
      rw [← sizeofTy_unqual, stripConst_unqual, hty, sizeofTy_ptr]
    have hal_t : alignofTy tags ty.stripConst = 8 := by
      rw [← alignofTy_unqual, stripConst_unqual, hty, alignofTy_ptr]
    have hvt_s : ValScalarTyped ty.stripConst .null := by
      unfold ValScalarTyped; rw [stripConst_unqual, hty]; exact Or.inl rfl
    obtain ⟨_, hwr', _, hrd'⟩ := writeVal_scalar_some hnc hbm1 rfl
      (hsz_t ▸ hin) (hal_t ▸ hal_blk) hvt_s
    rw [hw] at hwr'; cases hwr'
    obtain ⟨_, _, hm2eq⟩ := writeVal_blocks_eq hbm1 hw
    have hrd_ty : Sem.readVal tags m2' m.nextBlock 0 ty = some .null := by
      unfold Sem.readVal at hrd' ⊢
      rw [stripConst_unqual] at hrd'; exact hrd'
    exact ⟨rfl, _, hm2eq, rfl, hin, hal_blk, hrd_ty⟩

private theorem alloc_uninitPtrCell {m m1 : Mem}
    {sz al : Nat} {ba : UInt64} {h1 : sz < ptrDiffLimit} {h2 : 0 < al} {h3 : ba.toNat % al = 0}
    {bid : BlockId}
    (hsz : 8 ≤ sz) (hal : al = 8)
    (ha : m.alloc sz al .rw .stack ba (fun _ => .undef) h1 h2 h3 = (bid, m1)) :
    bid = m.nextBlock ∧ m1.nextBlock = m.nextBlock + 1 ∧
    (∀ b, b < m.nextBlock → m1.blocks b = m.blocks b) ∧
    ∃ blk, m1.blocks bid = some blk ∧ blk.perm = .rw ∧
      Mem.inBounds blk 0 8 = true ∧ Mem.isAligned blk 0 8 = true := by
  have hbid : bid = m.nextBlock := (congrArg Prod.fst ha).symm
  have hm1 : m1 = (m.alloc sz al .rw .stack ba (fun _ => .undef) h1 h2 h3).2 :=
    (congrArg Prod.snd ha).symm
  subst hbid hm1
  refine ⟨rfl, alloc_snd_nextBlock _ _ _ _ _ _ _ _ _ _,
    fun b hb => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt hb),
    ⟨sz, al, .rw, .stack, ba, fun _ => .undef, h1, h2, h3⟩,
    alloc_blocks_eq _ _ _ _ _ _ _ _ _ _, rfl,
    (by unfold Mem.inBounds; simp [Int64.toInt_zero]; omega),
    (by unfold Mem.isAligned; simp [Int64.toInt_zero]; subst hal; exact h3)⟩

private theorem alloc_writePlace_ptr {tags : TypeEnv} {m m1 : Mem}
    {sz al : Nat} {ba : UInt64} {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : ba.toNat % al = 0}
    {bid : BlockId} {ty el vty : CTy} {v : Val}
    (hsz_eq : sz = 8) (hal_eq : al = 8) (hty : ty.unqual = .ptr el) (hvt : ValScalarTyped (.ptr el) v)
    (ha : m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba = (bid, m1)) :
    ∃ r m2, Sem.writePlace tags m1 bid 0 ty.stripConst (.rval v vty) = some (r, m2) ∧
      bid = m.nextBlock ∧ m2.nextBlock = m.nextBlock + 1 ∧
      (∀ b, b < m.nextBlock → m2.blocks b = m.blocks b) ∧
      PtrCell tags m2 (.ptr bid 0) bid 0 ty v := by
  have hbid : bid = m.nextBlock := (congrArg Prod.fst ha).symm
  have hm1 : m1 = (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2 :=
    (congrArg Prod.snd ha).symm
  subst hbid hm1
  have hbm1 : (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2.blocks m.nextBlock =
      some ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ := alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have hin : Mem.inBounds ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ 0 8 = true := by
    unfold Mem.inBounds; simp [Int64.toInt_zero]; omega
  have hal_blk : Mem.isAligned ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ 0 8 = true := by
    unfold Mem.isAligned; simp [Int64.toInt_zero]; subst hal_eq; exact hba
  have hsz_t : sizeofTy tags ty.stripConst = 8 := by
    rw [← sizeofTy_unqual, stripConst_unqual, hty, sizeofTy_ptr]
  have hal_t : alignofTy tags ty.stripConst = 8 := by
    rw [← alignofTy_unqual, stripConst_unqual, hty, alignofTy_ptr]
  have hvt_s : ValScalarTyped ty.stripConst v := by
    unfold ValScalarTyped; rw [stripConst_unqual, hty]; exact hvt
  obtain ⟨m2, hwr, _, hrd⟩ := writeVal_scalar_some (stripConst_isConst ty) hbm1 rfl
    (hsz_t ▸ hin) (hal_t ▸ hal_blk) hvt_s
  have hcast : Sem.castVal (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2
      ty.stripConst v = some v := by
    unfold Sem.castVal; rw [stripConst_unqual, hty]
    rcases hvt with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hwp : Sem.writePlace tags (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2
      m.nextBlock 0 ty.stripConst (.rval v vty) = some (.rval v ty.stripConst, m2) := by
    unfold Sem.writePlace
    simp only [stripConst_unqual, hty, hcast, hwr, bind, Option.bind, pure, Pure.pure]
  obtain ⟨_, _, hm2eq⟩ := writeVal_blocks_eq hbm1 hwr
  have hrd_ty : Sem.readVal tags m2 m.nextBlock 0 ty = some v := by
    unfold Sem.readVal at hrd ⊢
    rwa [stripConst_unqual] at hrd
  exact ⟨_, m2, hwp, rfl,
    (writeVal_nextBlock hwr).trans (alloc_snd_nextBlock _ _ _ _ _ _ _ _ _ _),
    fun b hb => (writeVal_blocks_ne hwr (Nat.ne_of_lt hb)).trans
      (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt hb)),
    rfl, _, hm2eq, rfl, hin, hal_blk, hrd_ty⟩

private theorem alloc_writePlace_null {tags : TypeEnv} {m m1 : Mem}
    {sz al : Nat} {ba : UInt64} {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : ba.toNat % al = 0}
    {bid : BlockId} {ty el vty : CTy}
    (hsz_eq : sz = 8) (hal_eq : al = 8) (hty : ty.unqual = .ptr el)
    (ha : m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba = (bid, m1)) :
    ∃ r m2, Sem.writePlace tags m1 bid 0 ty.stripConst (.rval (.int .i32 0) vty) = some (r, m2) ∧
      bid = m.nextBlock ∧ m2.nextBlock = m.nextBlock + 1 ∧
      (∀ b, b < m.nextBlock → m2.blocks b = m.blocks b) ∧
      PtrCell tags m2 (.ptr bid 0) bid 0 ty .null := by
  have hbid : bid = m.nextBlock := (congrArg Prod.fst ha).symm
  have hm1 : m1 = (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2 :=
    (congrArg Prod.snd ha).symm
  subst hbid hm1
  have hbm1 : (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2.blocks m.nextBlock =
      some ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ := alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have hin : Mem.inBounds ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ 0 8 = true := by
    unfold Mem.inBounds; simp [Int64.toInt_zero]; omega
  have hal_blk : Mem.isAligned ⟨sz, al, .rw, .stack, ba, fun _ => .undef, hsz, hal, hba⟩ 0 8 = true := by
    unfold Mem.isAligned; simp [Int64.toInt_zero]; subst hal_eq; exact hba
  have hsz_t : sizeofTy tags ty.stripConst = 8 := by
    rw [← sizeofTy_unqual, stripConst_unqual, hty, sizeofTy_ptr]
  have hal_t : alignofTy tags ty.stripConst = 8 := by
    rw [← alignofTy_unqual, stripConst_unqual, hty, alignofTy_ptr]
  have hvt_s : ValScalarTyped ty.stripConst .null := by
    unfold ValScalarTyped; rw [stripConst_unqual, hty]; exact Or.inl rfl
  obtain ⟨m2, hwr, _, hrd⟩ := writeVal_scalar_some (stripConst_isConst ty) hbm1 rfl
    (hsz_t ▸ hin) (hal_t ▸ hal_blk) hvt_s
  have hcast : Sem.castVal (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2
      ty.stripConst (.int .i32 0) = some .null := by
    unfold Sem.castVal; rw [stripConst_unqual, hty]; rfl
  have hwp : Sem.writePlace tags (m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba).2
      m.nextBlock 0 ty.stripConst (.rval (.int .i32 0) vty) = some (.rval .null ty.stripConst, m2) := by
    unfold Sem.writePlace
    simp only [stripConst_unqual, hty, hcast, hwr, bind, Option.bind, pure, Pure.pure]
  obtain ⟨_, _, hm2eq⟩ := writeVal_blocks_eq hbm1 hwr
  have hrd_ty : Sem.readVal tags m2 m.nextBlock 0 ty = some .null := by
    unfold Sem.readVal at hrd ⊢
    rwa [stripConst_unqual] at hrd
  exact ⟨_, m2, hwp, rfl,
    (writeVal_nextBlock hwr).trans (alloc_snd_nextBlock _ _ _ _ _ _ _ _ _ _),
    fun b hb => (writeVal_blocks_ne hwr (Nat.ne_of_lt hb)).trans
      (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt hb)),
    rfl, _, hm2eq, rfl, hin, hal_blk, hrd_ty⟩

private theorem assign_ptr_add_u64_stmt {prog : Prog} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {rt : CTy}
    {dst src lenVar : String} {dstB srcB lenB : BlockId} {el : CTy}
    {bb : BlockId} {off0 : Int64} {len : BitVec IntKind.u64.bits}
    (hl_dst : env.lookup dst = some (dstB, .ptr el))
    (hl_src : env.lookup src = some (srcB, .ptr el))
    (hl_len : env.lookup lenVar = some (lenB, .typedef "size_t" (.int .u64)))
    (hel : el.unqual = .int .u8 ∨ el.unqual = .int .i8)
    (hpc_src : PtrCell prog.tags m (.ptr srcB 0) srcB 0 (.ptr el) (.ptr bb off0))
    (hrd_len : Sem.readVal prog.tags m lenB 0 (.typedef "size_t" (.int .u64)) = some (.int .u64 len))
    (hbuf : BufSlice m bb off0 len.toNat)
    {dstBlk : Block} (hne_bb : bb ≠ dstB)
    (hbm_dst : m.blocks dstB = some dstBlk) (hrw_dst : dstBlk.perm = .rw)
    (hin_dst : Mem.inBounds dstBlk 0 8 = true) (hal_dst : Mem.isAligned dstBlk 0 8 = true) :
    StmtSpecEx prog strictC17 ext Q env blks m os rt
      (.expr (.assign .eq (.var dst) (.binary .add (.var src) (.var lenVar))))
      (fun e' b' m' os' => e' = env ∧ b' = blks ∧ os' = os ∧
        KindPreserved m m' ∧ m'.nextBlock = m.nextBlock ∧ (∀ b, b ≠ dstB → m'.blocks b = m.blocks b) ∧
        PtrCell prog.tags m' (.ptr dstB 0) dstB 0 (.ptr el)
          (.ptr bb (Int64.ofInt (off0.toInt + len.toNat))) ∧
        SlicePtr m' bb off0 len.toNat (.ptr bb (Int64.ofInt (off0.toInt + len.toNat))) len.toNat)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False) := by
  have hsp0' : SlicePtr m bb off0 len.toNat (.ptr bb (Int64.ofInt (off0.toInt + (0 : Nat)))) 0 := by
    have h0 : Int64.ofInt (off0.toInt + (0 : Nat)) = off0 := by
      apply congrArg (fun x => ({ toUInt64 := { toBitVec := x } } : Int64))
      simp
    simpa [h0] using slicePtr_zero_of_bufSlice hbuf
  have happ := applyBinary_ptr_add_u64 (tags := prog.tags) (step := len) (t2 := .int .u64)
    hsp0' (by simp) hel
  have happ' : Sem.applyBinary strictC17 prog.tags m .add
      (.ptr bb off0) (.ptr el) (.int .u64 len) (.int .u64) =
      some (.ptr bb (Int64.ofInt (off0.toInt + ↑len.toNat)), .ptr el) := by
    have h0 : Int64.ofInt (off0.toInt + (0 : Nat)) = off0 := by
      apply congrArg (fun x => ({ toUInt64 := { toBitVec := x } } : Int64))
      simp
    simpa [h0] using happ
  have hrp_len : Sem.readPlace prog.tags m [] .rval lenB 0 (.typedef "size_t" (.int .u64)) =
      some (.rval (.int .u64 len) (.int .u64)) := by
    unfold Sem.readPlace
    dsimp only
    simp only [CTy.unqual, modSet_conflicts_nil, Bool.not_false, guard_true,
      hrd_len, Option.map_some, CTy.decay, bind, Option.bind]
  have hbin : PureExprSpec prog strictC17 ext Q env blks m os []
      (.binary .add (.var src) (.var lenVar))
      (fun v t => v = .ptr bb (Int64.ofInt (off0.toInt + len.toNat)) ∧ t = .ptr el) := by
    refine PureExprSpec.binary (pureExpr_ptrCell_var hl_src rfl hpc_src)
      (PureExprSpec.var_readPlace hl_len hrp_len) ?_
    rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨_, _, happ', rfl, rfl⟩
  have hvt_res : ValScalarTyped (.ptr el) (.ptr bb (Int64.ofInt (off0.toInt + len.toNat))) :=
    Or.inr ⟨bb, _, rfl⟩
  obtain ⟨m', hw, hwp, hnb, hne, hpc_dst⟩ :=
    writePlace_uninitPtrCell (ty := .ptr el) (el := el) rfl rfl hbm_dst hrw_dst hin_dst hal_dst hvt_res
  refine StmtSpecEx.mono (StmtSpecEx.expr (P := fun _ _ m1 os1 _ => m1 = m' ∧ os1 = os) ?_) ?_
    (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
  · refine ExprSpec.assign_eq (PureLvalSpec.var hl_dst).to_lval ?_
    rintro b off lty m1 os1 mods1 ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    refine ExprSpec.mono hbin.to_expr ?_
    rintro _ _ _ _ _ ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    exact ⟨modSet_conflicts_nil _ _ _, _, m', hwp, rfl, rfl⟩
  · rintro _ _ m1 os1 ⟨rfl, rfl, _, _, _, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, KindPreserved.of_writeVal hw, hnb, hne, hpc_dst,
      bufSlice_mono (hne bb hne_bb) hbuf, Nat.le_refl _, rfl⟩

/-- Top-level safety, termination, and frame preservation for `LookupStringInFixedSet`. -/
theorem LookupStringInFixedSet_safe {prog : Prog} {gEnv : Env} {ext : ExtHandler}
    (pf : LookupTUProgFacts prog)
    {m0 : Mem} {os0 : OSState} {graph key : Val} {length key_length : BitVec IntKind.u64.bits}
    {s0 : RunState}
    (hvt_graph : ValScalarTyped (.ptr (.const_ (.int .u8))) graph)
    (hvt_key : ValScalarTyped (.ptr (.const_ (.int .i8))) key)
    (hcall : callEntryState prog gEnv m0 os0 "LookupStringInFixedSet"
      [graph, .int .u64 length, key, .int .u64 key_length] = some s0)
    (hpre : LookupStringInFixedSetPre prog.tags prog.globalEnv m0
      [graph, .int .u64 length, key, .int .u64 key_length]) :
    WPTerm prog strictC17 ext (fun rv m' _ => LookupStringInFixedSetPost m0 rv m') s0 := by
  unfold callEntryState at hcall
  rw [pf.proto_LookupStringInFixedSet] at hcall
  simp only [bind, Option.bind, pure, Pure.pure, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil] at hcall
  cases hcall
  have hvt_all : ∀ pv ∈ lookupTU_fn_LookupStringInFixedSet.params.zip
      [graph, .int .u64 length, key, .int .u64 key_length], ValScalarTyped pv.1.ty pv.2 := by
    intro pv hpv
    simp only [lookupTU_fn_LookupStringInFixedSet, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl | rfl
    · exact hvt_graph
    · unfold ValScalarTyped; simp [CTy.unqual]
    · exact hvt_key
    · unfold ValScalarTyped; simp [CTy.unqual]
  have hco : Sem.coerceCallArgs m0
      (lookupTU_fn_LookupStringInFixedSet.params.map (·.ty))
      lookupTU_fn_LookupStringInFixedSet.variadic
      ([(graph, .void), (.int .u64 length, .void), (key, .void)] ++
        [(.int .u64 key_length, .void)]) =
      some [graph, .int .u64 length, key, .int .u64 key_length] :=
    coerceCallArgs_of_valScalarTyped rfl hvt_all
  have hwit := pushCallParams_exists_of_scalar prog.tags
    (prog.fnStatics "LookupStringInFixedSet" ++ prog.globalEnv)
    [] { regs := [], mem := m0, os := os0 }
    (prog.fnStatics "LookupStringInFixedSet" ++ prog.globalEnv) [] m0 0
    (Refines.init prog.tags (prog.fnStatics "LookupStringInFixedSet" ++ prog.globalEnv) m0 os0)
    (lookupTU_fn_LookupStringInFixedSet.params.zip [graph, .int .u64 length, key, .int .u64 key_length])
    hvt_all
  have hdet : Sem.stepDet prog strictC17
      (.running (.expr (.ret (.rval (.int .u64 key_length) .void)
        [.callArgF "LookupStringInFixedSet"
          (.fnPtr (.int .i32) [.ptr (.const_ (.int .u8)), .typedef "size_t" (.int .u64),
            .ptr (.const_ (.int .i8)), .typedef "size_t" (.int .u64)] false)
          [(graph, .void), (.int .u64 length, .void), (key, .void)] []])
        .returnVal []) gEnv [] m0 os0 (.stop (.int .i32))) =
      some (.callFn "LookupStringInFixedSet"
        (.fnPtr (.int .i32) [.ptr (.const_ (.int .u8)), .typedef "size_t" (.int .u64),
          .ptr (.const_ (.int .i8)), .typedef "size_t" (.int .u64)] false)
        ([(graph, .void), (.int .u64 length, .void), (key, .void)] ++
          [(.int .u64 key_length, .void)])
        [] .returnVal gEnv [] m0 os0 (.stop (.int .i32))) := rfl
  refine WPTerm.of_call_internal hdet pf.fn_LookupStringInFixedSet hco ?_ ?_
  · simpa [lookupTU_fn_LookupStringInFixedSet] using hwit
  intro base callEnv callBlks m_call hpush
  dsimp only [lookupTU_fn_LookupStringInFixedSet] at hpush
  have hf_call : LocalFrameMem m0 m_call callBlks :=
    pushCallParams_localFrameMem (LocalFrameMem.init m0) hpush
  obtain ⟨_, _, _, m1, hw1, hp2⟩ := pushCallParams_cons_inv hpush
  obtain ⟨hm1_nb, hm1_eq, hpc_graph0⟩ :=
    pushParam_ptr (ty := .ptr (.const_ (.int .u8))) (el := .const_ (.int .u8))
      rfl rfl rfl hvt_graph hw1
  obtain ⟨_, _, _, m2, hw2, hp3⟩ := pushCallParams_cons_inv hp2
  obtain ⟨hm2_nb, hm2_eq, hrd_len0⟩ :=
    pushParam_u64 (ty := .typedef "size_t" (.int .u64)) rfl rfl rfl hw2
  obtain ⟨_, _, _, m3, hw3, hp4⟩ := pushCallParams_cons_inv hp3
  obtain ⟨hm3_nb, hm3_eq, hpc_key0⟩ :=
    pushParam_ptr (ty := .ptr (.const_ (.int .i8))) (el := .const_ (.int .i8))
      rfl rfl rfl hvt_key hw3
  obtain ⟨_, _, _, m4, hw4, hp5⟩ := pushCallParams_cons_inv hp4
  obtain ⟨hm4_nb, hm4_eq, hrd_klen0⟩ :=
    pushParam_u64 (ty := .typedef "size_t" (.int .u64)) rfl rfl rfl hw4
  have hzip0 : List.zipWith Prod.mk ([] : List Param) (List.take 0 ([] : List Val)) = [] := rfl
  rw [hzip0, pushCallParams_zero, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hp5
  rcases hp5 with ⟨hce_eq, hcb_eq, hm4_eq_call⟩
  subst hce_eq hcb_eq hm4_eq_call
  let graphB := m0.nextBlock
  let lenB := m1.nextBlock
  let keyB := m2.nextBlock
  let klB := m3.nextBlock
  let baseEnv := prog.fnStatics "LookupStringInFixedSet" ++ prog.globalEnv
  let envCall := ("key_length", klB, .typedef "size_t" (.int .u64)) ::
    ("key", keyB, .ptr (.const_ (.int .i8))) ::
    ("length", lenB, .typedef "size_t" (.int .u64)) ::
    ("graph", graphB, .ptr (.const_ (.int .u8))) :: baseEnv
  let blksCall := [klB, keyB, lenB, graphB]
  have hnb1 : m1.nextBlock = m0.nextBlock + 1 := hm1_nb
  have hnb2 : m2.nextBlock = m0.nextBlock + 2 := hm2_nb.trans (congrArg (· + 1) hnb1)
  have hnb3 : m3.nextBlock = m0.nextBlock + 3 := hm3_nb.trans (congrArg (· + 1) hnb2)
  have hnb4 : m4.nextBlock = m0.nextBlock + 4 := hm4_nb.trans (congrArg (· + 1) hnb3)
  have h1_lt : ∀ b, b < m0.nextBlock → b < m1.nextBlock := fun b hb => hnb1 ▸ Nat.lt_succ_of_lt hb
  have h2_lt : ∀ b, b < m0.nextBlock → b < m2.nextBlock := fun b hb => hnb2 ▸ Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hb)
  have h3_lt : ∀ b, b < m0.nextBlock → b < m3.nextBlock := fun b hb => hnb3 ▸ Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hb))
  have hm_below_call : ∀ b, b < m0.nextBlock → m4.blocks b = m0.blocks b := fun b hb =>
    (hm4_eq b (h3_lt b hb)).trans ((hm3_eq b (h2_lt b hb)).trans ((hm2_eq b (h1_lt b hb)).trans (hm1_eq b hb)))
  have hgraph_lt1 : graphB < m1.nextBlock := hnb1 ▸ Nat.lt_succ_self _
  have hgraph_lt2 : graphB < m2.nextBlock := hnb2 ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  have hgraph_lt3 : graphB < m3.nextBlock := hnb3 ▸ Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
  have hgraph_lt4 : graphB < m4.nextBlock := hnb4 ▸ Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))
  have hlen_eq : lenB = m0.nextBlock + 1 := hnb1
  have hlen_lt2 : lenB < m2.nextBlock := by rw [hlen_eq, hnb2]; exact Nat.lt_succ_self _
  have hlen_lt3 : lenB < m3.nextBlock := by rw [hlen_eq, hnb3]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  have hlen_lt4 : lenB < m4.nextBlock := by rw [hlen_eq, hnb4]; exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
  have hkey_eq : keyB = m0.nextBlock + 2 := hnb2
  have hkey_lt3 : keyB < m3.nextBlock := by rw [hkey_eq, hnb3]; exact Nat.lt_succ_self _
  have hkey_lt4 : keyB < m4.nextBlock := by rw [hkey_eq, hnb4]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  have hkl_eq : klB = m0.nextBlock + 3 := hnb3
  have hkl_lt4 : klB < m4.nextBlock := by rw [hkl_eq, hnb4]; exact Nat.lt_succ_self _
  have hpc_graph : PtrCell prog.tags m4 (.ptr graphB 0) graphB 0 (.ptr (.const_ (.int .u8))) graph :=
    hpc_graph0.of_blocks_eq ((hm4_eq graphB hgraph_lt3).trans
      ((hm3_eq graphB hgraph_lt2).trans (hm2_eq graphB hgraph_lt1)))
  have hrd_len : Sem.readVal prog.tags m4 lenB 0 (.typedef "size_t" (.int .u64)) =
      some (.int .u64 length) := by
    have heq := (hm4_eq lenB hlen_lt3).trans (hm3_eq lenB hlen_lt2)
    exact (readVal_of_blocks_eq heq).trans hrd_len0
  have hpc_key : PtrCell prog.tags m4 (.ptr keyB 0) keyB 0 (.ptr (.const_ (.int .i8))) key :=
    hpc_key0.of_blocks_eq (hm4_eq keyB hkey_lt3)
  have hrd_klen : Sem.readVal prog.tags m4 klB 0 (.typedef "size_t" (.int .u64)) =
      some (.int .u64 key_length) := hrd_klen0
  have htab_call : MultibyteTableReady prog.tags m4 prog.globalEnv :=
    multibyteTable_of_below hpre.1 hm_below_call
  rcases hpre with ⟨htab0, graph', key', len', klen', hargs_eq, hbuf_g, hbuf_k⟩
  simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs_eq
  rcases hargs_eq with ⟨rfl, rfl, rfl, rfl⟩
  refine StmtSpecEx.to_callFrame
    (PostNorm := fun _ _ _ _ => False)
    (PostRet := fun rv b m' _ => b = blksCall ∧
      ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧ LocalFrameMem m0 m' blksCall)
    ?_
    (fun _ _ _ _ h => False.elim h)
    (fun cv blks' m' os' _ ⟨hb, r, hcv, hfm'⟩ => by
      subst hb hcv
      have hro : ROExt m0 (m'.freeStack blksCall) := localFrameMem_roExt_freeStack hfm'
      have hcast : Sem.castVal (m'.freeStack blksCall) (.int .i32) (.int .i32 r) =
          some (.int .i32 r) := by
        simp only [Sem.castVal, Sem.ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?,
          Bool.false_eq_true, ↓reduceIte, IntKind.signed, Option.some.injEq, Val.int.injEq,
          heq_eq_eq, true_and]
        exact BitVec.ofInt_toInt
      have hstep : Sem.stepDet prog strictC17
          (.running (.expr (.ret (.rval (.int .i32 r) (.int .i32)) []) .returnVal [])
            gEnv [] (m'.freeStack blksCall) os' (.stop (.int .i32))) =
          some (.next (.returned (.int .i32 r) ((m'.freeStack blksCall).freeStack []) os')) := by
        unfold Sem.stepDet Sem.unwindReturn Sem.Cont.topRetTy
        dsimp only [Option.bind]
        simp only [CTy.isVoid, hcast, Option.map_some]
        rfl
      rw [freeStack_nil] at hstep
      exact WPTerm.of_det hstep (.returned ⟨hro, r, rfl⟩))
  -- Body of `LookupStringInFixedSet`: outer `block_cons`
  refine StmtSpecEx.mono
    (StmtSpecEx.block_cons
      (PNi := fun _ _ _ _ => False) (PBi := fun _ _ _ _ => False)
      (PCi := fun _ _ _ _ => False)
      (PRi := fun rv b m' _ => ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧
        LocalFrameMem m0 m' (b ++ blksCall))
      ?_)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, h⟩ => False.elim h)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, h⟩ => False.elim h)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, h⟩ => False.elim h)
    (fun v b m' os' ⟨hb, b0, m0', hm', r, hrv, hfm'⟩ => by
      subst hb hm'; exact ⟨rfl, r, hrv, hfm'.freeStack_sub⟩)
  -- Track local declarations inside `LookupStringInFixedSet`
  have hsz_ptr : max 1 (sizeofTy prog.tags (.ptr (.const_ (.int .u8)))) < ptrDiffLimit := by
    rw [sizeofTy_ptr, ptrDiffLimit_val]; decide
  have hal_ptr : 0 < max 1 (alignofTy prog.tags (.ptr (.const_ (.int .u8)))) := by
    rw [alignofTy_ptr]; decide
  have hsz_ptr_i8 : max 1 (sizeofTy prog.tags (.ptr (.const_ (.int .i8)))) < ptrDiffLimit := by
    rw [sizeofTy_ptr, ptrDiffLimit_val]; decide
  have hal_ptr_i8 : 0 < max 1 (alignofTy prog.tags (.ptr (.const_ (.int .i8)))) := by
    rw [alignofTy_ptr]; decide
  let AfterDecl1 : Env → List BlockId → Mem → OSState → Prop := fun e b m os =>
    ∃ posB, e = ("pos", posB, .ptr (.const_ (.int .u8))) :: envCall ∧ b = [posB] ∧ os = os0 ∧
      posB = m4.nextBlock ∧ m.nextBlock = m4.nextBlock + 1 ∧
      (∀ c, c < m4.nextBlock → m.blocks c = m4.blocks c) ∧
      LocalFrameMem m0 m ([posB] ++ blksCall) ∧
      PtrCell prog.tags m (.ptr posB 0) posB 0 (.ptr (.const_ (.int .u8))) graph
  refine StmtsSpecEx.cons (P1 := AfterDecl1) ?_ ?_
  · -- 1. `const unsigned char *pos = graph;`
    have hl_g0 : envCall.lookup "graph" = some (graphB, .ptr (.const_ (.int .u8))) := by
      dsimp [envCall, List.lookup]
    refine StmtSpecEx.decl (StmtSpecEx.decls_some rfl rfl hsz_ptr hal_ptr
      (pureExpr_ptrCell_var hl_g0 rfl hpc_graph).to_expr ?_)
    rintro _ _ m_g os_g _ ⟨⟨rfl, rfl⟩, hm_g, hos_g, _⟩ base1 posB m1 hba1 ha1
    subst m_g; subst os_g
    obtain ⟨_, m1w, hwp1, hpos_id, hm1w_nb, hm1w_eq, hpc_pos1⟩ :=
      alloc_writePlace_ptr (ty := .ptr (.const_ (.int .u8))) (el := .const_ (.int .u8))
        (vty := .ptr (.const_ (.int .u8)))
        (by rw [sizeofTy_ptr]; rfl) (by rw [alignofTy_ptr]; rfl) rfl hvt_graph ha1
    have hf1 : LocalFrameMem m0 m1w ([posB] ++ blksCall) :=
      localFrameMem_of_writePlace (hf_call.alloc_stack ha1) (.head _) hwp1
    let env1 := ("pos", posB, .ptr (.const_ (.int .u8))) :: envCall
    exact ⟨_, m1w, hwp1, StmtSpecEx.mono (StmtSpecEx.decls_nil _ _ _ _ env1 [posB] m1w os0 _)
      (fun e b m' os' ⟨he, hb, hm', hos'⟩ => by
        subst e; subst b; subst m'; subst os'
        exact ⟨posB, rfl, rfl, rfl, hpos_id, hm1w_nb, hm1w_eq, hf1, hpc_pos1⟩)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)⟩
  rintro _ _ m1w os1w ⟨posB, rfl, rfl, hos1w, hpos_id, hm1w_nb, hm1w_eq, hf1, hpc_pos1⟩
  subst os1w
  let env1 := ("pos", posB, .ptr (.const_ (.int .u8))) :: envCall
  let AfterDecl2 : Env → List BlockId → Mem → OSState → Prop := fun e b m os =>
    ∃ endB, e = ("end", endB, .ptr (.const_ (.int .u8))) :: env1 ∧ b = [endB, posB] ∧ os = os0 ∧
      endB = m4.nextBlock + 1 ∧ m.nextBlock = m4.nextBlock + 2 ∧
      (∀ c, c < m4.nextBlock → m.blocks c = m4.blocks c) ∧
      LocalFrameMem m0 m ([endB, posB] ++ blksCall) ∧
      PtrCell prog.tags m (.ptr posB 0) posB 0 (.ptr (.const_ (.int .u8))) graph ∧
      (∃ endBlk, m.blocks endB = some endBlk ∧ endBlk.perm = .rw ∧
        Mem.inBounds endBlk 0 8 = true ∧ Mem.isAligned endBlk 0 8 = true)
  refine StmtsSpecEx.cons (P1 := AfterDecl2) ?_ ?_
  · -- 2. `const unsigned char *end;`
    refine StmtSpecEx.decl (StmtSpecEx.decls_none rfl rfl hsz_ptr hal_ptr ?_)
    intro base2 endB m2 hba2 ha2
    obtain ⟨hend_id, hm2_nb, hm2_eq, endBlk2, hbm_end2, hrw_end2, hin_end2, hal_end2⟩ :=
      alloc_uninitPtrCell (by rw [sizeofTy_ptr]; decide) (by rw [alignofTy_ptr]; rfl) ha2
    have hf2 : LocalFrameMem m0 m2 ([endB, posB] ++ blksCall) := hf1.alloc_stack ha2
    have hpos_lt2 : posB < m1w.nextBlock := by rw [hpos_id, hm1w_nb]; exact Nat.lt_succ_self _
    have hm2_below4 : ∀ c, c < m4.nextBlock → m2.blocks c = m4.blocks c := fun c hc =>
      (hm2_eq c (hm1w_nb ▸ Nat.lt_succ_of_lt hc)).trans (hm1w_eq c hc)
    let env2 := ("end", endB, .ptr (.const_ (.int .u8))) :: env1
    exact StmtSpecEx.mono (StmtSpecEx.decls_nil _ _ _ _ env2 [endB, posB] m2 os0 _)
      (fun e b m' os' ⟨he, hb, hm', hos'⟩ => by
        subst e; subst b; subst m'; subst os'
        exact ⟨endB, rfl, rfl, rfl, hend_id.trans hm1w_nb, hm2_nb.trans (congrArg (· + 1) hm1w_nb),
          hm2_below4, hf2, hpc_pos1.of_blocks_eq (hm2_eq posB hpos_lt2),
          ⟨endBlk2, hbm_end2, hrw_end2, hin_end2, hal_end2⟩⟩)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
  rintro _ _ m2 os2 ⟨endB, rfl, rfl, hos2, hend_id, hm2_nb, hm2_below4, hf2, hpc_pos2, hbm_end2⟩
  subst os2
  let env2 := ("end", endB, .ptr (.const_ (.int .u8))) :: env1
  let AfterDecl3 : Env → List BlockId → Mem → OSState → Prop := fun e b m os =>
    ∃ offB, e = ("offset", offB, .ptr (.const_ (.int .u8))) :: env2 ∧ b = [offB, endB, posB] ∧ os = os0 ∧
      offB = m4.nextBlock + 2 ∧ m.nextBlock = m4.nextBlock + 3 ∧
      (∀ c, c < m4.nextBlock → m.blocks c = m4.blocks c) ∧
      LocalFrameMem m0 m ([offB, endB, posB] ++ blksCall) ∧
      PtrCell prog.tags m (.ptr posB 0) posB 0 (.ptr (.const_ (.int .u8))) graph ∧
      PtrCell prog.tags m (.ptr offB 0) offB 0 (.ptr (.const_ (.int .u8))) graph ∧
      (∃ endBlk, m.blocks endB = some endBlk ∧ endBlk.perm = .rw ∧
        Mem.inBounds endBlk 0 8 = true ∧ Mem.isAligned endBlk 0 8 = true)
  refine StmtsSpecEx.cons (P1 := AfterDecl3) ?_ ?_
  · -- 3. `const unsigned char *offset = pos;`
    have hl_pos2 : env2.lookup "pos" = some (posB, .ptr (.const_ (.int .u8))) := by
      dsimp [env2, env1, List.lookup]
    refine StmtSpecEx.decl (StmtSpecEx.decls_some rfl rfl hsz_ptr hal_ptr
      (pureExpr_ptrCell_var hl_pos2 rfl hpc_pos2).to_expr ?_)
    rintro _ _ m2' os2' _ ⟨⟨rfl, rfl⟩, hm2', hos2', _⟩ base3 offB m3 hba3 ha3
    subst m2'; subst os2'
    obtain ⟨_, m3w, hwp3, hoff_id, hm3w_nb, hm3w_eq, hpc_off3⟩ :=
      alloc_writePlace_ptr (ty := .ptr (.const_ (.int .u8))) (el := .const_ (.int .u8))
        (vty := .ptr (.const_ (.int .u8)))
        (by rw [sizeofTy_ptr]; rfl) (by rw [alignofTy_ptr]; rfl) rfl hvt_graph ha3
    have hf3 : LocalFrameMem m0 m3w ([offB, endB, posB] ++ blksCall) :=
      localFrameMem_of_writePlace (hf2.alloc_stack ha3) (.head _) hwp3
    have hpos_lt3 : posB < m2.nextBlock := by rw [hpos_id, hm2_nb]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    have hend_lt3 : endB < m2.nextBlock := by rw [hend_id, hm2_nb]; exact Nat.lt_succ_self _
    have hm3_below4 : ∀ c, c < m4.nextBlock → m3w.blocks c = m4.blocks c := fun c hc =>
      (hm3w_eq c (hm2_nb ▸ Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hc))).trans (hm2_below4 c hc)
    obtain ⟨endBlk2, hbm_end2', hrw_e2, hin_e2, hal_e2⟩ := hbm_end2
    let env3 := ("offset", offB, .ptr (.const_ (.int .u8))) :: env2
    exact ⟨_, m3w, hwp3, StmtSpecEx.mono (StmtSpecEx.decls_nil _ _ _ _ env3 [offB, endB, posB] m3w os0 _)
      (fun e b m' os' ⟨he, hb, hm', hos'⟩ => by
        subst e; subst b; subst m'; subst os'
        exact ⟨offB, rfl, rfl, rfl, hoff_id.trans hm2_nb, hm3w_nb.trans (congrArg (· + 1) hm2_nb),
          hm3_below4, hf3, hpc_pos2.of_blocks_eq (hm3w_eq posB hpos_lt3), hpc_off3,
          ⟨endBlk2, (hm3w_eq endB hend_lt3).trans hbm_end2', hrw_e2, hin_e2, hal_e2⟩⟩)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)⟩
  rintro _ _ m3w os3w ⟨offB, rfl, rfl, hos3w, hoff_id, hm3w_nb, hm3_below4, hf3, hpc_pos3, hpc_off3, hbm_end3⟩
  subst os3w
  let env3 := ("offset", offB, .ptr (.const_ (.int .u8))) :: env2
  let AfterDecl4 : Env → List BlockId → Mem → OSState → Prop := fun e b m os =>
    ∃ keB, e = ("key_end", keB, .ptr (.const_ (.int .i8))) :: env3 ∧ b = [keB, offB, endB, posB] ∧ os = os0 ∧
      keB = m4.nextBlock + 3 ∧ m.nextBlock = m4.nextBlock + 4 ∧
      (∀ c, c < m4.nextBlock → m.blocks c = m4.blocks c) ∧
      LocalFrameMem m0 m ([keB, offB, endB, posB] ++ blksCall) ∧
      PtrCell prog.tags m (.ptr posB 0) posB 0 (.ptr (.const_ (.int .u8))) graph ∧
      PtrCell prog.tags m (.ptr offB 0) offB 0 (.ptr (.const_ (.int .u8))) graph ∧
      (∃ endBlk, m.blocks endB = some endBlk ∧ endBlk.perm = .rw ∧
        Mem.inBounds endBlk 0 8 = true ∧ Mem.isAligned endBlk 0 8 = true) ∧
      (∃ keBlk, m.blocks keB = some keBlk ∧ keBlk.perm = .rw ∧
        Mem.inBounds keBlk 0 8 = true ∧ Mem.isAligned keBlk 0 8 = true)
  refine StmtsSpecEx.cons (P1 := AfterDecl4) ?_ ?_
  · -- 4. `const char *key_end;`
    refine StmtSpecEx.decl (StmtSpecEx.decls_none rfl rfl hsz_ptr_i8 hal_ptr_i8 ?_)
    intro base4 keB m4d hba4 ha4
    obtain ⟨hke_id, hm4d_nb, hm4d_eq, keBlk4, hbm_ke4, hrw_ke4, hin_ke4, hal_ke4⟩ :=
      alloc_uninitPtrCell (by rw [sizeofTy_ptr]; decide) (by rw [alignofTy_ptr]; rfl) ha4
    have hf4d : LocalFrameMem m0 m4d ([keB, offB, endB, posB] ++ blksCall) := hf3.alloc_stack ha4
    have hpos_lt4 : posB < m3w.nextBlock := by rw [hpos_id, hm3w_nb]; exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
    have hend_lt4 : endB < m3w.nextBlock := by rw [hend_id, hm3w_nb]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    have hoff_lt4 : offB < m3w.nextBlock := by rw [hoff_id, hm3w_nb]; exact Nat.lt_succ_self _
    have hm4d_below4 : ∀ c, c < m4.nextBlock → m4d.blocks c = m4.blocks c := fun c hc =>
      (hm4d_eq c (hm3w_nb ▸ Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hc)))).trans (hm3_below4 c hc)
    obtain ⟨endBlk3, hbm_end3', hrw_e3, hin_e3, hal_e3⟩ := hbm_end3
    let env4 := ("key_end", keB, .ptr (.const_ (.int .i8))) :: env3
    exact StmtSpecEx.mono (StmtSpecEx.decls_nil _ _ _ _ env4 [keB, offB, endB, posB] m4d os0 _)
      (fun e b m' os' ⟨he, hb, hm', hos'⟩ => by
        subst e; subst b; subst m'; subst os'
        exact ⟨keB, rfl, rfl, rfl, hke_id.trans hm3w_nb, hm4d_nb.trans (congrArg (· + 1) hm3w_nb),
          hm4d_below4, hf4d, hpc_pos3.of_blocks_eq (hm4d_eq posB hpos_lt4),
          hpc_off3.of_blocks_eq (hm4d_eq offB hoff_lt4),
          ⟨endBlk3, (hm4d_eq endB hend_lt4).trans hbm_end3', hrw_e3, hin_e3, hal_e3⟩,
          ⟨keBlk4, hbm_ke4, hrw_ke4, hin_ke4, hal_ke4⟩⟩)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
  rintro _ _ m4d os4d ⟨keB, rfl, rfl, hos4d, hke_id, hm4d_nb, hm4d_below4, hf4d, hpc_pos4, hpc_off4, hbm_end4, hbm_ke4⟩
  subst os4d
  let env4 := ("key_end", keB, .ptr (.const_ (.int .i8))) :: env3
  let AfterDecl5 : Env → List BlockId → Mem → OSState → Prop := fun e b m os =>
    ∃ mbB, e = ("multibyte_start", mbB, .ptr (.const_ (.int .i8))) :: env4 ∧
      b = [mbB, keB, offB, endB, posB] ∧ os = os0 ∧
      mbB = m4.nextBlock + 4 ∧ m.nextBlock = m4.nextBlock + 5 ∧
      (∀ c, c < m4.nextBlock → m.blocks c = m4.blocks c) ∧
      LocalFrameMem m0 m ([mbB, keB, offB, endB, posB] ++ blksCall) ∧
      PtrCell prog.tags m (.ptr posB 0) posB 0 (.ptr (.const_ (.int .u8))) graph ∧
      PtrCell prog.tags m (.ptr offB 0) offB 0 (.ptr (.const_ (.int .u8))) graph ∧
      PtrCell prog.tags m (.ptr mbB 0) mbB 0 (.ptr (.const_ (.int .i8))) .null ∧
      (∃ endBlk, m.blocks endB = some endBlk ∧ endBlk.perm = .rw ∧
        Mem.inBounds endBlk 0 8 = true ∧ Mem.isAligned endBlk 0 8 = true) ∧
      (∃ keBlk, m.blocks keB = some keBlk ∧ keBlk.perm = .rw ∧
        Mem.inBounds keBlk 0 8 = true ∧ Mem.isAligned keBlk 0 8 = true)
  refine StmtsSpecEx.cons (P1 := AfterDecl5) ?_ ?_
  · -- 5. `const char *multibyte_start = 0;`
    refine StmtSpecEx.decl (StmtSpecEx.decls_some rfl rfl hsz_ptr_i8 hal_ptr_i8
      (PureExprSpec.lit _ _ _ _ _ _ _ _ _ 0 .i32 .none .dec none).to_expr ?_)
    rintro _ _ m4d' os4d' _ ⟨⟨rfl, rfl⟩, hm4d', hos4d', _⟩ base5 mbB m5 hba5 ha5
    subst m4d'; subst os4d'
    obtain ⟨_, m5w, hwp5, hmb_id, hm5w_nb, hm5w_eq, hpc_mb5⟩ :=
      alloc_writePlace_null (ty := .ptr (.const_ (.int .i8))) (el := .const_ (.int .i8))
        (vty := .int .i32)
        (by rw [sizeofTy_ptr]; rfl) (by rw [alignofTy_ptr]; rfl) rfl ha5
    have hf5 : LocalFrameMem m0 m5w ([mbB, keB, offB, endB, posB] ++ blksCall) :=
      localFrameMem_of_writePlace (hf4d.alloc_stack ha5) (.head _) hwp5
    have hpos_lt5 : posB < m4d.nextBlock := by rw [hpos_id, hm4d_nb]; exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))
    have hend_lt5 : endB < m4d.nextBlock := by rw [hend_id, hm4d_nb]; exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
    have hoff_lt5 : offB < m4d.nextBlock := by rw [hoff_id, hm4d_nb]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    have hke_lt5 : keB < m4d.nextBlock := by rw [hke_id, hm4d_nb]; exact Nat.lt_succ_self _
    have hm5_below4 : ∀ c, c < m4.nextBlock → m5w.blocks c = m4.blocks c := fun c hc =>
      (hm5w_eq c (hm4d_nb ▸ Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hc))))).trans (hm4d_below4 c hc)
    obtain ⟨endBlk4, hbm_end4', hrw_e4, hin_e4, hal_e4⟩ := hbm_end4
    obtain ⟨keBlk4, hbm_ke4', hrw_k4, hin_k4, hal_k4⟩ := hbm_ke4
    let env5 := ("multibyte_start", mbB, .ptr (.const_ (.int .i8))) :: env4
    exact ⟨_, m5w, hwp5, StmtSpecEx.mono (StmtSpecEx.decls_nil _ _ _ _ env5 [mbB, keB, offB, endB, posB] m5w os0 _)
      (fun e b m' os' ⟨he, hb, hm', hos'⟩ => by
        subst e; subst b; subst m'; subst os'
        exact ⟨mbB, rfl, rfl, rfl, hmb_id.trans hm4d_nb, hm5w_nb.trans (congrArg (· + 1) hm4d_nb),
          hm5_below4, hf5,
          hpc_pos4.of_blocks_eq (hm5w_eq posB hpos_lt5),
          hpc_off4.of_blocks_eq (hm5w_eq offB hoff_lt5),
          hpc_mb5,
          ⟨endBlk4, (hm5w_eq endB hend_lt5).trans hbm_end4', hrw_e4, hin_e4, hal_e4⟩,
          ⟨keBlk4, (hm5w_eq keB hke_lt5).trans hbm_ke4', hrw_k4, hin_k4, hal_k4⟩⟩)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)⟩
  -- Remaining 5 statements after local decls
  rintro _ _ mD osD ⟨mbB, rfl, rfl, hosD, hmb_id, hmD_nb, hmD_below4, hfD,
    hpc_posD, hpc_offD, hpc_mbD,
    ⟨endBlkD, hbm_endD, hrw_endD, hin_endD, hal_endD⟩,
    ⟨keBlkD, hbm_keD, hrw_keD, hin_keD, hal_keD⟩⟩
  subst osD
  have hlt_pe : posB < endB := by rw [hpos_id, hend_id]; exact Nat.lt_succ_self _
  have hlt_eo : endB < offB := by rw [hend_id, hoff_id]; exact Nat.lt_succ_self _
  have hlt_ok : offB < keB := by rw [hoff_id, hke_id]; exact Nat.lt_succ_self _
  have hlt_km : keB < mbB := by rw [hke_id, hmb_id]; exact Nat.lt_succ_self _
  have hlt_mn : mbB < mD.nextBlock := by rw [hmb_id, hmD_nb]; exact Nat.lt_succ_self _
  have hmD_below : ∀ c, c < m0.nextBlock → mD.blocks c = m0.blocks c := fun c hc =>
    (hmD_below4 c (by rw [hnb4]; exact Nat.lt_of_lt_of_le hc (Nat.le_add_right _ 4))).trans (hm_below_call c hc)
  have hpc_gD : PtrCell prog.tags mD (.ptr graphB 0) graphB 0 (.ptr (.const_ (.int .u8))) graph :=
    hpc_graph.of_blocks_eq (hmD_below4 graphB hgraph_lt4)
  have hpc_kD : PtrCell prog.tags mD (.ptr keyB 0) keyB 0 (.ptr (.const_ (.int .i8))) key :=
    hpc_key.of_blocks_eq (hmD_below4 keyB hkey_lt4)
  have hrd_lD : Sem.readVal prog.tags mD lenB 0 (.typedef "size_t" (.int .u64)) =
      some (.int .u64 length) :=
    (readVal_of_blocks_eq (hmD_below4 lenB hlen_lt4)).trans hrd_len
  have hrd_klD : Sem.readVal prog.tags mD klB 0 (.typedef "size_t" (.int .u64)) =
      some (.int .u64 key_length) :=
    (readVal_of_blocks_eq (hmD_below4 klB hkl_lt4)).trans hrd_klen
  let outerBlks := [mbB, keB, offB, endB, posB]
  let envOuter := ("multibyte_start", mbB, .ptr (.const_ (.int .i8))) :: env4
  have hlu_g : envOuter.lookup "graph" = some (graphB, .ptr (.const_ (.int .u8))) := by
    dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
  have hlu_l : envOuter.lookup "length" = some (lenB, .typedef "size_t" (.int .u64)) := by
    dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
  have hlu_k : envOuter.lookup "key" = some (keyB, .ptr (.const_ (.int .i8))) := by
    dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
  have hlu_kl : envOuter.lookup "key_length" = some (klB, .typedef "size_t" (.int .u64)) := by
    dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
  have hlu_pos : envOuter.lookup "pos" = some (posB, .ptr (.const_ (.int .u8))) := by
    dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
  have hlu_end : envOuter.lookup "end" = some (endB, .ptr (.const_ (.int .u8))) := by
    dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
  have hlu_off : envOuter.lookup "offset" = some (offB, .ptr (.const_ (.int .u8))) := by
    dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
  have hlu_ke : envOuter.lookup "key_end" = some (keB, .ptr (.const_ (.int .i8))) := by
    dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
  have hlu_mb : envOuter.lookup "multibyte_start" = some (mbB, .ptr (.const_ (.int .i8))) := by
    dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
  -- Step 6: `if (!graph || !key) return -1;`
  let AfterGuard : Env → List BlockId → Mem → OSState → Prop := fun e b m os =>
    e = envOuter ∧ b = outerBlks ∧ m = mD ∧ os = os0 ∧
    ∃ (gb : BlockId) (goff0 : Int64) (kb : BlockId) (koff0 : Int64),
      graph = .ptr gb goff0 ∧ BufSlice mD gb goff0 length.toNat ∧ gb < m0.nextBlock ∧
      key = .ptr kb koff0 ∧ BufSlice mD kb koff0 key_length.toNat ∧ kb < m0.nextBlock
  refine StmtsSpecEx.cons (P1 := AfterGuard) ?_ ?_
  · have hbg : ∃ bg : Bool, Sem.isTruthy graph = some bg ∧ (bg = false ↔ graph = .null) := by
      rcases hbuf_g with rfl | ⟨_, _, rfl, _⟩
      · exact ⟨false, rfl, by simp⟩
      · exact ⟨true, rfl, by simp⟩
    have hbk : ∃ bk : Bool, Sem.isTruthy key = some bk ∧ (bk = false ↔ key = .null) := by
      rcases hbuf_k with rfl | ⟨_, _, rfl, _⟩
      · exact ⟨false, rfl, by simp⟩
      · exact ⟨true, rfl, by simp⟩
    obtain ⟨bg, hbg_tr, hbg_null⟩ := hbg
    obtain ⟨bk, hbk_tr, hbk_null⟩ := hbk
    refine StmtSpecEx.ifStmt
      (Pc := fun rv rty m' os' _ =>
        rty = .int .i32 ∧ m' = mD ∧ os' = os0 ∧
        rv = .int .i32 (if !bg || !bk then 1 else 0))
      (ExprSpec.logOr
        (boolNot_exprSpec (expr_ptrCell_var hlu_g rfl hpc_gD)
          (fun _ _ _ _ _ ⟨hv, _⟩ => ⟨bg, by subst hv; exact hbg_tr⟩))
        (fun rv1 _ m1 os1 _ ⟨v1, _, b1, ⟨hv1, _, hm1, hos1, _⟩, hb1, hrv1, _⟩ ht1 => by
          subst v1; subst m1; subst os1; subst rv1
          have hb1_eq : b1 = bg := Option.some.inj (hb1.symm.trans hbg_tr)
          subst b1
          have hbg_f : bg = false := by
            cases bg with
            | false => rfl
            | true => simp [Sem.isTruthy] at ht1
          exact ⟨rfl, rfl, rfl, by simp [hbg_f]⟩)
        (fun rv1 _ m1 os1 _ ⟨v1, _, b1, ⟨hv1, _, hm1, hos1, _⟩, hb1, hrv1, _⟩ hf1 => by
          subst v1; subst m1; subst os1; subst rv1
          have hb1_eq : b1 = bg := Option.some.inj (hb1.symm.trans hbg_tr)
          subst b1
          have hbg_t : bg = true := by
            cases bg with
            | true => rfl
            | false => simp [Sem.isTruthy, IntKind.bits] at hf1
          refine ExprSpec.mono
            (boolNot_exprSpec (expr_ptrCell_var hlu_k rfl hpc_kD)
              (fun _ _ _ _ _ ⟨hv, _⟩ => ⟨bk, by subst hv; exact hbk_tr⟩)) ?_
          rintro rv2 rty2 m2 os2 _ ⟨v2, _, b2, ⟨hv2, _, hm2, hos2, _⟩, hb2, hrv2, _⟩
          subst v2; subst m2; subst os2; subst rv2
          have hb2_eq : b2 = bk := Option.some.inj (hb2.symm.trans hbk_tr)
          subst b2
          exact ⟨!bk, by cases bk <;> simp [Sem.isTruthy, IntKind.bits],
            rfl, rfl, rfl, by simp [hbg_t]⟩)
        (fun rv1 _ _ _ _ ⟨v1, _, b1, ⟨hv1, _⟩, hb1, hrv1, _⟩ => by
          subst v1; subst rv1
          exact ⟨!b1, by cases b1 <;> simp [Sem.isTruthy, IntKind.bits]⟩))
      (fun rv _ _ _ _ ⟨_, _, _, hrv⟩ => by
        subst hrv; exact ⟨!bg || !bk, by cases (!bg || !bk) <;> simp [Sem.isTruthy, IntKind.bits]⟩)
      (fun _ _ m' os' _ ⟨_, hm', hos', _⟩ _ => by
        subst m'; subst os'
        exact StmtSpecEx.mono (retNegOne_stmtSpec ⟨_, rfl, hfD⟩)
          (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
          (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => h))
      (fun _ _ m' os' _ ⟨_, hm', hos', hrv⟩ hf => by
        subst m'; subst os'
        have hnor : (!bg || !bk) = false := by
          cases hbo : (!bg || !bk) with
          | false => rfl
          | true => simp [hrv, hbo, Sem.isTruthy, IntKind.bits] at hf
        have hbg_t : bg = true := by cases bg <;> simp at hnor; rfl
        have hbk_t : bk = true := by cases bk <;> simp at hnor; rfl
        have hg_nn : graph ≠ .null := fun h => by
          have : bg = false := (hbg_null).2 h
          cases hbg_t ▸ this
        have hk_nn : key ≠ .null := fun h => by
          have : bk = false := (hbk_null).2 h
          cases hbk_t ▸ this
        rcases hbuf_g with hnull | ⟨gb, goff0, hgeq, hbufg⟩
        · exact False.elim (hg_nn hnull)
        rcases hbuf_k with hnull | ⟨kb, koff0, hkeq, hbufk⟩
        · exact False.elim (hk_nn hnull)
        have hgb_lt : gb < m0.nextBlock := by
          obtain ⟨_, hbg_blk, _⟩ := hbufg
          exact lt_nextBlock_of_some hbg_blk
        have hkb_lt : kb < m0.nextBlock := by
          obtain ⟨_, hkb_blk, _⟩ := hbufk
          exact lt_nextBlock_of_some hkb_blk
        exact ⟨rfl, rfl, rfl, rfl, gb, goff0, kb, koff0,
          hgeq, bufSlice_mono (hmD_below gb hgb_lt) hbufg, hgb_lt,
          hkeq, bufSlice_mono (hmD_below kb hkb_lt) hbufk, hkb_lt⟩)
  -- Step 7 & 8: `end = graph + length; key_end = key + key_length;`
  rintro _ _ mD' osD' ⟨rfl, rfl, hmD', hosD', gb, goff0, kb, koff0, hgr_eq, hbufg, hgb_lt, hkey_eq, hbufk, hkb_lt⟩
  subst mD'; subst osD'; subst graph; subst key
  have hgb_lt4 : gb < m4.nextBlock := Nat.lt_of_lt_of_le hgb_lt (hnb4 ▸ Nat.le_add_right _ 4)
  have hkb_lt4 : kb < m4.nextBlock := Nat.lt_of_lt_of_le hkb_lt (hnb4 ▸ Nat.le_add_right _ 4)
  have hgb_ne_end : gb ≠ endB := Nat.ne_of_lt (hend_id ▸ Nat.lt_succ_of_lt hgb_lt4)
  have hkb_ne_end : kb ≠ endB := Nat.ne_of_lt (hend_id ▸ Nat.lt_succ_of_lt hkb_lt4)
  have hgb_ne_ke : gb ≠ keB :=
    Nat.ne_of_lt (hke_id ▸ Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hgb_lt4)))
  have hkb_ne_ke : kb ≠ keB :=
    Nat.ne_of_lt (hke_id ▸ Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hkb_lt4)))
  refine StmtsSpecEx.cons
    (P1 := fun e b mE osE => e = envOuter ∧ b = outerBlks ∧ osE = os0 ∧
      KindPreserved mD mE ∧ mE.nextBlock = mD.nextBlock ∧ (∀ b, b ≠ endB → mE.blocks b = mD.blocks b) ∧
      PtrCell prog.tags mE (.ptr endB 0) endB 0 (.ptr (.const_ (.int .u8)))
        (.ptr gb (Int64.ofInt (goff0.toInt + length.toNat))) ∧
      SlicePtr mE gb goff0 length.toNat (.ptr gb (Int64.ofInt (goff0.toInt + length.toNat))) length.toNat)
    (StmtSpecEx.mono
      (assign_ptr_add_u64_stmt hlu_end hlu_g hlu_l (.inl rfl) hpc_gD hrd_lD hbufg
        hgb_ne_end hbm_endD hrw_endD hin_endD hal_endD)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => False.elim h)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h))
    ?_
  rintro _ _ mE osE ⟨rfl, rfl, hosE, hkpDE, hmE_nb, hmE_ne, hpc_endE, hseE⟩
  subst osE
  have hpc_kE : PtrCell prog.tags mE (.ptr keyB 0) keyB 0 (.ptr (.const_ (.int .i8)))
      (.ptr kb koff0) := hpc_kD.of_blocks_eq (hmE_ne keyB (Nat.ne_of_lt (hend_id ▸ Nat.lt_succ_of_lt hkey_lt4)))
  have hrd_klE : Sem.readVal prog.tags mE klB 0 (.typedef "size_t" (.int .u64)) =
      some (.int .u64 key_length) :=
    (readVal_of_blocks_eq (hmE_ne klB (Nat.ne_of_lt (hend_id ▸ Nat.lt_succ_of_lt hkl_lt4)))).trans hrd_klD
  have hbufkE : BufSlice mE kb koff0 key_length.toNat :=
    bufSlice_mono (hmE_ne kb hkb_ne_end) hbufk
  have hbm_keE : mE.blocks keB = some keBlkD :=
    (hmE_ne keB (Nat.ne_of_lt (Nat.lt_trans hlt_eo hlt_ok)).symm).trans hbm_keD
  refine StmtsSpecEx.cons
    (P1 := fun e b mK osK => e = envOuter ∧ b = outerBlks ∧ osK = os0 ∧
      KindPreserved mE mK ∧ mK.nextBlock = mE.nextBlock ∧ (∀ b, b ≠ keB → mK.blocks b = mE.blocks b) ∧
      PtrCell prog.tags mK (.ptr keB 0) keB 0 (.ptr (.const_ (.int .i8)))
        (.ptr kb (Int64.ofInt (koff0.toInt + key_length.toNat))) ∧
      SlicePtr mK kb koff0 key_length.toNat
        (.ptr kb (Int64.ofInt (koff0.toInt + key_length.toNat))) key_length.toNat)
    (StmtSpecEx.mono
      (assign_ptr_add_u64_stmt hlu_ke hlu_k hlu_kl (.inr rfl) hpc_kE hrd_klE hbufkE
        hkb_ne_ke hbm_keE hrw_keD hin_keD hal_keD)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => False.elim h)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h))
    ?_
  rintro _ _ mK osK ⟨rfl, rfl, hosK, hkpEK, hmK_nb, hmK_ne, hpkeK, hskeK⟩
  subst osK
  -- Build `DriverLayout` and initial `OuterLoopState` at `mK`
  have hfE : LocalFrameMem m0 mE (outerBlks ++ blksCall) := by
    have hch : ∀ b, b ∉ [endB] → mE.blocks b = mD.blocks b := fun b hb =>
      hmE_ne b (fun h => hb (List.mem_singleton.mpr h))
    have hsub : ∀ b ∈ [endB], b ∈ outerBlks ++ blksCall := fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact List.mem_append_left _ (by simp [outerBlks])
    exact localFrameMem_of_kindPreserved hfD hkpDE (hmE_nb ▸ Nat.le_refl _) hch hsub
  have hfK : LocalFrameMem m0 mK (outerBlks ++ blksCall) := by
    have hch : ∀ b, b ∉ [keB] → mK.blocks b = mE.blocks b := fun b hb =>
      hmK_ne b (fun h => hb (List.mem_singleton.mpr h))
    have hsub : ∀ b ∈ [keB], b ∈ outerBlks ++ blksCall := fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact List.mem_append_left _ (by simp [outerBlks])
    exact localFrameMem_of_kindPreserved hfE hkpEK (hmK_nb ▸ Nat.le_refl _) hch hsub
  have htabK : MultibyteTableReady prog.tags mK prog.globalEnv :=
    multibyteTable_of_below htab0 fun b hb =>
      let hb4 : b < m4.nextBlock := Nat.lt_of_lt_of_le hb (hnb4 ▸ Nat.le_add_right _ 4)
      (hmK_ne b (Nat.ne_of_lt (hke_id ▸ Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hb4))))).trans
        ((hmE_ne b (Nat.ne_of_lt (hend_id ▸ Nat.lt_succ_of_lt hb4))).trans (hmD_below b hb))
  have hframe_eq : ∀ b, b ≠ endB → b ≠ keB → mK.blocks b = mD.blocks b := fun b hb1 hb2 =>
    (hmK_ne b hb2).trans (hmE_ne b hb1)
  have hkey_lt_pos : keyB < posB := hpos_id ▸ hkey_lt4
  have dl : DriverLayout m0 gb kb posB endB offB keB mbB keyB outerBlks blksCall envOuter :=
    { gb_lt := hgb_lt
      kb_lt := hkb_lt
      pos_in := by simp [outerBlks]
      end_in := by simp [outerBlks]
      off_in := by simp [outerBlks]
      ke_in := by simp [outerBlks]
      mb_in := by simp [outerBlks]
      key_in := by simp [blksCall]
      lu_pos := hlu_pos
      lu_end := hlu_end
      lu_off := hlu_off
      lu_key := hlu_k
      lu_ke := hlu_ke
      lu_mb := hlu_mb
      nlu_GetNextOffset := by
        dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
        exact pf.nstat_GetNextOffset
      nlu_IsEOL := by
        dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
        exact pf.nstat_IsEOL
      nlu_IsMatch := by
        dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
        exact pf.nstat_IsMatch
      nlu_NextPos := by
        dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
        exact pf.nstat_NextPos
      nlu_GetReturnValue := by
        dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
        exact pf.nstat_GetReturnValue
      nlu_IsEndCharMatch := by
        dsimp [envOuter, env4, env3, env2, env1, envCall, List.lookup]
        exact pf.nstat_IsEndCharMatch
      pos_ne_end := Nat.ne_of_lt hlt_pe
      pos_ne_off := Nat.ne_of_lt (Nat.lt_trans hlt_pe hlt_eo)
      pos_ne_ke := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans hlt_pe hlt_eo) hlt_ok)
      pos_ne_mb := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans (Nat.lt_trans hlt_pe hlt_eo) hlt_ok) hlt_km)
      pos_ne_key := (Nat.ne_of_lt hkey_lt_pos).symm
      end_ne_off := Nat.ne_of_lt hlt_eo
      end_ne_ke := Nat.ne_of_lt (Nat.lt_trans hlt_eo hlt_ok)
      end_ne_mb := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans hlt_eo hlt_ok) hlt_km)
      end_ne_key := (Nat.ne_of_lt (Nat.lt_trans hkey_lt_pos hlt_pe)).symm
      off_ne_ke := Nat.ne_of_lt hlt_ok
      off_ne_mb := Nat.ne_of_lt (Nat.lt_trans hlt_ok hlt_km)
      off_ne_key := (Nat.ne_of_lt (Nat.lt_trans hkey_lt_pos (Nat.lt_trans hlt_pe hlt_eo))).symm
      ke_ne_mb := Nat.ne_of_lt hlt_km
      ke_ne_key := (Nat.ne_of_lt (Nat.lt_trans hkey_lt_pos (Nat.lt_trans (Nat.lt_trans hlt_pe hlt_eo) hlt_ok))).symm
      mb_ne_key := (Nat.ne_of_lt (Nat.lt_trans hkey_lt_pos
        (Nat.lt_trans (Nat.lt_trans (Nat.lt_trans hlt_pe hlt_eo) hlt_ok) hlt_km))).symm }
  have hgo0 : Int64.ofInt (goff0.toInt + ↑(0 : Nat)) = goff0 := by
    apply congrArg (fun x => ({ toUInt64 := { toBitVec := x } } : Int64))
    simp
  have hko0 : Int64.ofInt (koff0.toInt + ↑(0 : Nat)) = koff0 := by
    apply congrArg (fun x => ({ toUInt64 := { toBitVec := x } } : Int64))
    simp
  have hsp_g0K : SlicePtr mK gb goff0 length.toNat (.ptr gb (Int64.ofInt (goff0.toInt + ↑(0 : Nat)))) 0 := by
    simpa [hgo0] using slicePtr_zero_of_bufSlice
      (bufSlice_mono (hframe_eq gb hgb_ne_end hgb_ne_ke) hbufg)
  have hsp_k0K : SlicePtr mK kb koff0 key_length.toNat (.ptr kb (Int64.ofInt (koff0.toInt + ↑(0 : Nat)))) 0 := by
    simpa [hko0] using slicePtr_zero_of_bufSlice (bufSlice_mono (hmK_ne kb hkb_ne_ke) hbufkE)
  have hsK : OuterLoopState prog m0 gb goff0 length.toNat kb koff0 key_length.toNat
      (outerBlks ++ blksCall) posB endB offB keB mbB keyB 0 0 0 .null mK :=
    ⟨hfK, htabK, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      by simpa [hgo0] using hpc_posD.of_blocks_eq (hframe_eq posB dl.pos_ne_end dl.pos_ne_ke),
      hsp_g0K,
      hpc_endE.of_blocks_eq (hmK_ne endB dl.end_ne_ke),
      slicePtr_mono (hmK_ne gb hgb_ne_ke) hseE,
      by simpa [hgo0] using hpc_offD.of_blocks_eq (hframe_eq offB dl.end_ne_off.symm dl.off_ne_ke),
      hsp_g0K,
      by simpa [hko0] using hpc_kE.of_blocks_eq (hmK_ne keyB dl.ke_ne_key.symm),
      hsp_k0K, hpkeK, hskeK,
      hpc_mbD.of_blocks_eq (hframe_eq mbB dl.end_ne_mb.symm dl.ke_ne_mb.symm),
      Or.inl rfl⟩
  -- Step 9 & 10: `while (GetNextOffset(&pos, end, &offset)) { ... }` then `return -1;`
  let OuterInv : Nat → Env → List BlockId → Mem → OSState → Prop := fun n e b m _ =>
    e = envOuter ∧ b = outerBlks ∧
    ∃ pidx oidx kidx mb,
      n = outerMeasure length.toNat pidx oidx ∧
      OuterLoopState prog m0 gb goff0 length.toNat kb koff0 key_length.toNat
        (outerBlks ++ blksCall) posB endB offB keB mbB keyB pidx oidx kidx mb m
  let AfterLoop : Env → List BlockId → Mem → OSState → Prop := fun e b m _ =>
    e = envOuter ∧ b = outerBlks ∧ LocalFrameMem m0 m (outerBlks ++ blksCall)
  refine StmtsSpecEx.cons (P1 := AfterLoop) ?_ ?_
  · refine StmtSpecEx.whileStmt OuterInv (n0 := outerMeasure length.toNat 0 0)
      ⟨rfl, rfl, 0, 0, 0, .null, rfl, hsK⟩ ?_
    rintro n e b m os ⟨rfl, rfl, pidx, oidx, kidx, mb, hnm, hs⟩
    subst hnm
    have hcond := getNextOffset_call_expr (ext := ext)
      (Q := fun rv m' _ => LookupStringInFixedSetPost m0 rv m')
      (os := os) pf dl hs
    refine ⟨_, hcond,
      (fun _ _ _ _ _ ⟨_, r, _, _, hrv, _, _, _, _⟩ => by
        subst hrv; exact ⟨r.toNat != 0, by simp [Sem.isTruthy]⟩),
      (fun _ _ m' _ _ ⟨_, r, _, _, _, _, _, _, hs'⟩ _ => ⟨rfl, rfl, hs'.1⟩),
      ?_⟩
    rintro _ _ m' osc _ ⟨_, r, pidx', oidx', hrv, _, hole, hplt, hs'⟩ ht
    have hnz : r.toNat ≠ 0 := by simpa [hrv, Sem.isTruthy] using ht
    have hplt' : pidx < pidx' := hplt hnz
    refine ⟨fun e'' b'' m'' _ => e'' = envOuter ∧ b'' = outerBlks ∧
        ∃ pidx'' oidx'' kidx'' mb'', oidx < oidx'' ∧
          OuterLoopState prog m0 gb goff0 length.toNat kb koff0 key_length.toNat
            (outerBlks ++ blksCall) posB endB offB keB mbB keyB pidx'' oidx'' kidx'' mb'' m'',
      fun e'' b'' m'' _ => e'' = envOuter ∧ b'' = outerBlks ∧
        ∃ pidx'' oidx'' kidx'' mb'',
          oidx ≤ oidx'' ∧ (oidx'' = oidx → pidx < pidx'') ∧
          OuterLoopState prog m0 gb goff0 length.toNat kb koff0 key_length.toNat
            (outerBlks ++ blksCall) posB endB offB keB mbB keyB pidx'' oidx'' kidx'' mb'' m'',
      StmtSpecEx.mono
        (outerBody_stmtSpec (ext := ext) (Q := fun rv m' _ => LookupStringInFixedSetPost m0 rv m')
          (os_entry := osc) pf dl hole hplt' hs'
          (fun rv b m'' _ => ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧
            LocalFrameMem m0 m'' (b ++ blksCall))
          (fun v r m'' _ hrv' hfm'' => ⟨r, hrv', hfm''⟩))
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h),
      (fun e'' b'' m'' _ ⟨he'', hb'', pidx'', oidx'', kidx'', mb'', ho_lt, hs''⟩ => by
        subst e''; subst b''
        exact ⟨outerMeasure length.toNat pidx'' oidx'',
          outerMeasure_lt_of_step hs''.2.2.2.1 hs''.2.2.1 ho_lt,
          rfl, rfl, pidx'', oidx'', kidx'', mb'', rfl, hs''⟩),
      (fun e'' b'' m'' _ ⟨he'', hb'', pidx'', oidx'', kidx'', mb'', ho_le, hp_lt, hs''⟩ => by
        subst e''; subst b''
        by_cases heq : oidx = oidx''
        · exact ⟨outerMeasure length.toNat pidx'' oidx'',
            outerMeasure_lt_of_continue hs''.2.2.2.1 hs''.2.2.1 (Nat.le_of_eq heq) (hp_lt heq.symm),
            rfl, rfl, pidx'', oidx'', kidx'', mb'', rfl, hs''⟩
        · have ho_lt : oidx < oidx'' := Nat.lt_of_le_of_ne ho_le heq
          exact ⟨outerMeasure length.toNat pidx'' oidx'',
            outerMeasure_lt_of_step hs''.2.2.2.1 hs''.2.2.1 ho_lt,
            rfl, rfl, pidx'', oidx'', kidx'', mb'', rfl, hs''⟩)⟩
  · rintro _ _ m' _ ⟨rfl, rfl, hfm'⟩
    exact StmtsSpecEx.singleton (StmtSpecEx.mono
      (retNegOne_stmtSpec ⟨_, rfl, hfm'⟩)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => h))

/-- Combined module-level safety & termination contract for `Libpsl.Code.src.Lookup` (`lookup_string_in_fixed_set.c`). -/
theorem libpslLookupSafe {prog : Prog} {gEnv : Env} {ext : ExtHandler}
    (pf : LookupTUProgFacts prog) :
    (∀ {m : Mem} {os : OSState} {graph : Val} {length : BitVec IntKind.u64.bits} {s0 : RunState},
      ValScalarTyped (.ptr (.const_ (.int .u8))) graph →
      callEntryState prog gEnv m os "GetUtfMode" [graph, .int .u64 length] = some s0 →
      (length.toNat = 0 ∨ ∃ b off0, graph = .ptr b off0 ∧ BufSlice m b off0 length.toNat) →
      WPTerm prog strictC17 ext
        (fun rv m' _ => GetUtfModePost m [graph, .int .u64 length] rv m') s0) ∧
    (∀ {m0 : Mem} {os0 : OSState} {graph key : Val} {length key_length : BitVec IntKind.u64.bits}
      {s0 : RunState},
      ValScalarTyped (.ptr (.const_ (.int .u8))) graph →
      ValScalarTyped (.ptr (.const_ (.int .i8))) key →
      callEntryState prog gEnv m0 os0 "LookupStringInFixedSet"
        [graph, .int .u64 length, key, .int .u64 key_length] = some s0 →
      LookupStringInFixedSetPre prog.tags prog.globalEnv m0
        [graph, .int .u64 length, key, .int .u64 key_length] →
      WPTerm prog strictC17 ext
        (fun rv m' _ => LookupStringInFixedSetPost m0 rv m') s0) :=
  ⟨fun hvt hcall hbuf => GetUtfMode_safe pf.fn_GetUtfMode pf.proto_GetUtfMode hvt hcall hbuf,
   fun hvt_g hvt_k hcall hpre => LookupStringInFixedSet_safe pf hvt_g hvt_k hcall hpre⟩

end Libpsl.LookupDriverProof
