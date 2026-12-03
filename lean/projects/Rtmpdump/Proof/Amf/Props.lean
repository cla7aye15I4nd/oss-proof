import Rtmpdump.Proof.Amf.Init

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-!
# Verified Proofs for `librtmp/amf.c` Property & Object Accessors (Wave B — 10 Public APIs)

1. `AMFProp_GetType`
2. `AMFProp_IsValid`
3. `AMFProp_GetNumber`
4. `AMFProp_GetBoolean`
5. `AMFProp_GetName`
6. `AMFProp_SetName`
7. `AMFProp_GetString`
8. `AMFProp_GetObject`
9. `AMF_CountProp`
10. `AMF3CD_GetProp`
-/

namespace Rtmpdump.Proof.Amf.Props

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open SepLogic.PCM.ApiTemplate SepLogic.PCM.LoopFreeTerm SepLogic.PCM.ContractBridge
open Rtmpdump.Spec Rtmpdump.Amf Rtmpdump.External.Strings Rtmpdump.Proof.Amf

/-! ## 1. Reusable Program, Layout, Step Combinators & Direct-Bridge Helpers -/

theorem fn_AMFProp_GetType : baseProg.fns "AMFProp_GetType" = some amfTU_fn_AMFProp_GetType := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMFProp_GetType : baseProg.fnProtos "AMFProp_GetType" =
    some (amfTU_fn_AMFProp_GetType.retTy, amfTU_fn_AMFProp_GetType.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMFProp_IsValid : baseProg.fns "AMFProp_IsValid" = some amfTU_fn_AMFProp_IsValid := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMFProp_IsValid : baseProg.fnProtos "AMFProp_IsValid" =
    some (amfTU_fn_AMFProp_IsValid.retTy, amfTU_fn_AMFProp_IsValid.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMFProp_GetNumber : baseProg.fns "AMFProp_GetNumber" = some amfTU_fn_AMFProp_GetNumber := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMFProp_GetNumber : baseProg.fnProtos "AMFProp_GetNumber" =
    some (amfTU_fn_AMFProp_GetNumber.retTy, amfTU_fn_AMFProp_GetNumber.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMFProp_GetBoolean : baseProg.fns "AMFProp_GetBoolean" = some amfTU_fn_AMFProp_GetBoolean := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMFProp_GetBoolean : baseProg.fnProtos "AMFProp_GetBoolean" =
    some (amfTU_fn_AMFProp_GetBoolean.retTy, amfTU_fn_AMFProp_GetBoolean.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMFProp_GetName : baseProg.fns "AMFProp_GetName" = some amfTU_fn_AMFProp_GetName := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMFProp_GetName : baseProg.fnProtos "AMFProp_GetName" =
    some (amfTU_fn_AMFProp_GetName.retTy, amfTU_fn_AMFProp_GetName.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMFProp_SetName : baseProg.fns "AMFProp_SetName" = some amfTU_fn_AMFProp_SetName := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMFProp_SetName : baseProg.fnProtos "AMFProp_SetName" =
    some (amfTU_fn_AMFProp_SetName.retTy, amfTU_fn_AMFProp_SetName.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMFProp_GetString : baseProg.fns "AMFProp_GetString" = some amfTU_fn_AMFProp_GetString := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMFProp_GetString : baseProg.fnProtos "AMFProp_GetString" =
    some (amfTU_fn_AMFProp_GetString.retTy, amfTU_fn_AMFProp_GetString.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMFProp_GetObject : baseProg.fns "AMFProp_GetObject" = some amfTU_fn_AMFProp_GetObject := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMFProp_GetObject : baseProg.fnProtos "AMFProp_GetObject" =
    some (amfTU_fn_AMFProp_GetObject.retTy, amfTU_fn_AMFProp_GetObject.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_CountProp : baseProg.fns "AMF_CountProp" = some amfTU_fn_AMF_CountProp := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_CountProp : baseProg.fnProtos "AMF_CountProp" =
    some (amfTU_fn_AMF_CountProp.retTy, amfTU_fn_AMF_CountProp.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF3CD_GetProp : baseProg.fns "AMF3CD_GetProp" = some amfTU_fn_AMF3CD_GetProp := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF3CD_GetProp : baseProg.fnProtos "AMF3CD_GetProp" =
    some (amfTU_fn_AMF3CD_GetProp.retTy, amfTU_fn_AMF3CD_GetProp.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

abbrev pvuUnionTy : CTy :=
  .anonUnion [("p_number", .flt .f64), ("p_aval", avalTy), ("p_object", amfObjTy)]

theorem sizeof_avalTy : sizeofTy baseTags avalTy = 16 := by cbv
theorem sizeof_const_avalTy : sizeofTy baseTags (.const_ avalTy) = 16 := by cbv
theorem sizeof_amfObjTy : sizeofTy baseTags amfObjTy = 16 := by cbv
theorem sizeof_const_amfObjTy : sizeofTy baseTags (.const_ amfObjTy) = 16 := by cbv

theorem field_AMFProp_vu :
    fieldLayout? baseTags (.structTy "AMFObjectProperty") "p_vu" = some (24, pvuUnionTy) := by cbv
theorem field_pvu_number :
    fieldLayout? baseTags pvuUnionTy "p_number" = some (0, .flt .f64) := by cbv
theorem field_pvu_aval :
    fieldLayout? baseTags pvuUnionTy "p_aval" = some (0, avalTy) := by cbv
theorem field_pvu_object :
    fieldLayout? baseTags pvuUnionTy "p_object" = some (0, amfObjTy) := by cbv

theorem enumConst_AMF_STRING : enumConst? baseTags "AMF_STRING" = some 2 := by cbv
theorem enumConst_AMF_OBJECT : enumConst? baseTags "AMF_OBJECT" = some 3 := by cbv

@[simp] theorem freeStack_nextBlock (m : Mem) (bids : List BlockId) :
    (m.freeStack bids).nextBlock = m.nextBlock := rfl

theorem modSet_conflicts_nil (b : BlockId) (off : Int64) (sz : Nat) :
    ModSet.conflicts [] b off sz = false := rfl

theorem le_nextBlock_succ {a b : BlockId} (h : b = a + 1) : a ≤ b := h ▸ Nat.le_succ a
theorem le_nextBlock_succ2 {a b c : BlockId} (h1 : b = a + 1) (h2 : c = b + 1) : a ≤ c :=
  h2 ▸ h1 ▸ Nat.le_trans (Nat.le_succ a) (Nat.le_succ (a + 1))

theorem int64_ofInt_toInt (x : Int64) : Int64.ofInt x.toInt = x := by
  apply Int64.toBitVec_inj.mp
  exact BitVec.ofInt_toInt

theorem int64_ofInt_add_zero (x : Int64) : Int64.ofInt (x.toInt + ((0 : Nat) : Int)) = x := by
  rw [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero, int64_ofInt_toInt]

theorem mem_isAligned_zero_of_eq {blk : Block} {a : Nat} (h : blk.align = a) :
    Mem.isAligned blk 0 a = true := h ▸ mem_isAligned_zero blk

theorem writeBytes_blocks_isAligned_zero {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    {blk : Block} {a : Nat} (hb : m.blocks b = some blk) (hw : m.writeBytes b off bs = some m')
    (hal : blk.align = a) :
    ∃ blk', m'.blocks b = some blk' ∧ Mem.isAligned blk' 0 a = true :=
  ⟨_, writeBytes_blocks_eq hb hw, mem_isAligned_zero_of_eq hal⟩

theorem writeBytes_nextBlock_eq {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    (hw : m.writeBytes b off bs = some m') : m'.nextBlock = m.nextBlock := by
  unfold Mem.writeBytes at hw
  split at hw
  · cases hw
  · split at hw
    · injection hw with heq; rw [← heq]
    · cases hw

theorem wp_call_internal {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {s : RunState} {sym : String} {fnTy : CTy} {fn : FnDef} {argVals : List (Val × CTy)}
    {coerced : List Val} {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hfn : prog.fns sym = some fn)
    (hco : coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some coerced)
    (hex : ∃ base callEnv callBlks m',
      pushCallParams prog.tags m base 0
        (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
          some (callEnv, callBlks, m'))
    (hk : ∀ base callEnv callBlks m',
      pushCallParams prog.tags m base 0
        (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
          some (callEnv, callBlks, m') →
      WP prog cfg ext n
        (.running (.stmt fn.body) callEnv callBlks m' os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ)
    (sig : internalCallCompatible fnTy fn = true := by first | assumption | rfl) :
    WP prog cfg ext n s Φ := by
  replace hco := coerceInternalArgs_eq_some.mpr ⟨sig, hco⟩
  refine WP.of_step ?_ ?_ ?_
  · cases s with
    | ub => cases hd
    | returned _ _ _ => cases hd
    | running _ _ _ _ _ _ => exact Bool.false_ne_true
  · intro v mv osv heq; subst heq; cases hd
  · intro s' hstep
    cases hstep with
    | det h => rw [hd] at h; cases h
    | det_ub h => rw [hd] at h; cases h
    | readUndefInt h => rw [hd] at h; cases h
    | strLit h => rw [hd] at h; cases h
    | localDecl h => rw [hd] at h; cases h
    | localDecl_ub h => rw [hd] at h; cases h
    | call_ext h hnfn => rw [hd] at h; cases h; rw [hfn] at hnfn; cases hnfn
    | call_ext_ub h hnfn => rw [hd] at h; cases h; rw [hfn] at hnfn; cases hnfn
    | call_internal_ub h hfn' hbad =>
      rw [hd] at h; cases h; rw [hfn] at hfn'; cases hfn'
      obtain ⟨base, callEnv, callBlks, m', hp⟩ := hex
      exact False.elim (hbad coerced base callEnv callBlks m' hco hp)
    | call_internal h hfn' hco' hpush =>
      rw [hd] at h; cases h; rw [hfn] at hfn'; cases hfn'; rw [hco] at hco'; cases hco'
      exact hk _ _ _ _ hpush

/-! ### Compact WP Step Combinators (Zero-Boilerplate Small-Step Rules) -/

theorem wp_var_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {v : Val} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hlu : env.lookup x = some (b, ty))
    (hnonagg : match ty.unqual with
      | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => False | _ => True)
    (hrd : Sem.readVal prog.tags m b 0 ty = some v)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval v ty.decay) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx []) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure, readPlace]
  rw [hlu]; dsimp only
  cases hu : ty.unqual <;> simp only [hu] at hnonagg
  all_goals first
    | exact False.elim hnonagg
    | (simp only [modSet_conflicts_nil, hrd]; rfl)

theorem wp_var_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hlu : env.lookup x = some (b, ty))
    (hk : WP prog cfg ext n (.running (.expr (.ret (.lval b 0 ty) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .lval (.var x) fs) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlu]; rfl) hk

theorem wp_var_struct {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {tag : String} {bs : List MemByte}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hlu : env.lookup x = some (b, ty))
    (hu : ty.unqual = .structTy tag)
    (hrd : m.readBytes b 0 (sizeofTy prog.tags ty) = some bs)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.structVal bs ty) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by
    dsimp only [stepExprPure, readPlace]; rw [hlu]; dsimp only; rw [hu]
    simp only [modSet_conflicts_nil, hrd]; rfl) hk

theorem wp_var_enum {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {ev : Int} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hlu : env.lookup x = none)
    (hen : enumConst? prog.tags x = some ev)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (ofIntCast .i32 ev) (.int .i32)) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlu, hen]) hk

theorem wp_arrow_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {off : Int64} {pty sty fty : CTy} {fld : String} {foff : Nat} {v : Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hnonagg : match fty.unqual with
      | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => False | _ => True)
    (hrd : Sem.readVal prog.tags m b (Int64.ofInt (off.toInt + foff)) fty = some v)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.ptr b off) pty) (.arrowF .rval fld :: fs)) ctx []) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]
  rw [hpty]; dsimp only; rw [hfl]
  dsimp only [bind, Option.bind, readPlace]
  cases hu : fty.unqual <;> simp only [hu] at hnonagg
  all_goals first
    | exact False.elim hnonagg
    | (simp only [modSet_conflicts_nil, hrd]; rfl)

theorem wp_arrow_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {off : Int64} {pty sty fty : CTy} {fld : String} {foff : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hk : WP prog cfg ext n (.running (.expr (.ret (.lval b (Int64.ofInt (off.toInt + foff)) fty) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.ptr b off) pty) (.arrowF .lval fld :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure]; rw [hpty]; dsimp only; rw [hfl]; rfl) hk

theorem wp_arrow_struct {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {off : Int64} {pty sty fty : CTy} {tag fld : String} {foff : Nat} {bs : List MemByte}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hu : fty.unqual = .structTy tag)
    (hrd : m.readBytes b (Int64.ofInt (off.toInt + foff)) (sizeofTy prog.tags fty) = some bs)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.structVal bs fty) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.ptr b off) pty) (.arrowF .rval fld :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by
    dsimp only [stepExprPure]; rw [hpty]; dsimp only; rw [hfl]
    dsimp only [bind, Option.bind, readPlace]; rw [hu]
    simp only [modSet_conflicts_nil, hrd]; rfl) hk

theorem wp_member_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {off : Int64} {sty fty : CTy} {fld : String} {foff : Nat} {v : Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hnonagg : match fty.unqual with
      | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => False | _ => True)
    (hrd : Sem.readVal prog.tags m b (Int64.ofInt (off.toInt + foff)) fty = some v)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.lval b off sty) (.memberF .rval fld :: fs)) ctx []) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]
  rw [hfl]
  dsimp only [bind, Option.bind, readPlace]
  cases hu : fty.unqual <;> simp only [hu] at hnonagg
  all_goals first
    | exact False.elim hnonagg
    | (simp only [modSet_conflicts_nil, hrd]; rfl)

theorem wp_member_struct {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {off : Int64} {sty fty : CTy} {tag fld : String} {foff : Nat} {bs : List MemByte}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hu : fty.unqual = .structTy tag)
    (hrd : m.readBytes b (Int64.ofInt (off.toInt + foff)) (sizeofTy prog.tags fty) = some bs)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.structVal bs fty) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.lval b off sty) (.memberF .rval fld :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by
    dsimp only [stepExprPure]; rw [hfl]; dsimp only [bind, Option.bind, readPlace]; rw [hu]
    simp only [modSet_conflicts_nil, hrd]; rfl) hk

theorem wp_deref_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {off : Int64} {pty el : CTy} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.lval b off el) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.ptr b off) pty) (.derefF .lval :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure]; rw [hpty]; rfl) hk

theorem wp_deref_struct {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {off : Int64} {pty el : CTy} {tag : String} {bs : List MemByte}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = .structTy tag)
    (hrd : m.readBytes b off (sizeofTy prog.tags el) = some bs)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.structVal bs el) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.ptr b off) pty) (.derefF .rval :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure]; rw [hpty]; dsimp only [bind, Option.bind, readPlace]; rw [hu]; simp [ModSet.conflicts, hrd]) hk

theorem wp_assign_struct {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {off : Int64} {lty rty : CTy} {bs : List MemByte} {m m' : Mem}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hlen : bs.length = sizeofTy prog.tags lty)
    (hwr : m.writeBytes b off bs = some m')
    (hk : WP prog cfg ext n (.running (.expr (.ret (.structVal bs lty) fs) ctx [⟨b, off, sizeofTy prog.tags lty⟩]) env blks m' os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.structVal bs rty) (.assignRhsF .eq b off lty :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure, assignOpToBin?, writePlace]; simp [ModSet.conflicts, hlen, hwr]) hk

theorem wp_bin_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {op : BinOp} {v1 v2 rv : Val} {t1 t2 rt : CTy} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hbin : applyBinary cfg prog.tags m op v1 t1 v2 t2 = some (rv, rt))
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval rv rt) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval v2 t2) (.binRhsF op v1 t1 :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure]; rw [hbin]; rfl) hk

theorem wp_cast_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {ty : CTy} {v cv : Val} {vty : CTy} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hcast : castVal m ty v = some cv)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval cv ty) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval v vty) (.castF ty :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure]; rw [hcast]; rfl) hk

theorem wp_branch {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {v : Val} {ty : CTy} {b : Bool} {t f : CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some b)
    (hk : WP prog cfg ext n (.running (.stmt (if b then t else f)) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval v ty) []) (.branch t f) []) env blks m os k) Φ := by
  refine WP.of_det ?_ hk
  rcases v with _ | _ | ⟨ik, bv⟩ | ⟨pb, po⟩ | _ | ⟨sym⟩ | _
  · cases ht
  · cases ht
  · change Option.map (fun b' => DetStep.next (.running (.stmt (if b' then t else f)) env blks m os k))
      (isTruthy (.int ik bv)) = _
    rw [ht]; rfl
  · change Option.map (fun b' => DetStep.next (.running (.stmt (if b' then t else f)) env blks m os k))
      (isTruthy (.ptr pb po)) = _
    rw [ht]; rfl
  · change Option.map (fun b' => DetStep.next (.running (.stmt (if b' then t else f)) env blks m os k))
      (isTruthy .null) = _
    rw [ht]; rfl
  · change Option.map (fun b' => DetStep.next (.running (.stmt (if b' then t else f)) env blks m os k))
      (isTruthy (.fnPtr sym)) = _
    rw [ht]; rfl
  · cases ht

theorem wp_logOr_short {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {v : Val} {ty : CTy} {r : CExpr} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some true)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval v ty) (.logOrF r :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure]; simp [ht]) hk

theorem wp_logOr_rhs {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {v : Val} {ty : CTy} {r : CExpr} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some false)
    (hk : WP prog cfg ext n (.running (.expr (.eval .rval r (.logOrEndF :: fs)) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval v ty) (.logOrF r :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure]; simp [ht]) hk

theorem wp_logOr_end {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {v : Val} {ty : CTy} {b : Bool} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some b)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .i32 (if b then 1 else 0)) (.int .i32)) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval v ty) (.logOrEndF :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure]; simp [ht]) hk

theorem wp_index_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {p : Val} {pty el : CTy} {ik : IntKind} {bv : BitVec ik.bits} {ity : CTy}
    {b : BlockId} {off : Int64} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hadd : evalPtrAdd cfg prog.tags m p el (if ik.signed then bv.toInt else (bv.toNat : Int)) = some (.ptr b off))
    (hk : WP prog cfg ext n (.running (.expr (.ret (.lval b off el) fs) ctx []) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.int ik bv) ity) (.indexIdxF .lval p pty :: fs)) ctx []) env blks m os k) Φ :=
  WP.of_exprPure (by dsimp only [stepExprPure, valAsInt?]; rw [hpty]; dsimp only [bind, Option.bind, readPlace]; simp [hadd]) hk

theorem wp_return_val_top {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {v cv : Val} {ty rt : CTy} {mods : ModSet} {env env0 : Env} {blks callBlks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hnv : rt.isVoid = false)
    (htop : k.topRetTy = rt)
    (hunw : unwindReturn m blks k = some (env0, [], rt, (m.freeStack blks).freeStack callBlks, [], .returnVal, .stop rt))
    (hcast1 : castVal m rt v = some cv)
    (hcast2 : castVal ((m.freeStack blks).freeStack callBlks) rt cv = some cv)
    (hΦ : Φ cv (((m.freeStack blks).freeStack callBlks).freeStack []) os) :
    WP prog cfg ext n (.running (.expr (.ret (.rval v ty) []) .returnVal mods) env blks m os k) Φ := by
  refine WP.of_det (s' := .running (.expr (.ret (.rval cv rt) []) .returnVal []) env0 [] ((m.freeStack blks).freeStack callBlks) os (.stop rt))
    ?_ (WP.of_det (s' := .returned cv (((m.freeStack blks).freeStack callBlks).freeStack []) os) ?_ (WP.ret hΦ))
  · cases v <;>
      (change (if k.topRetTy.isVoid = true then _ else
        Option.map (fun cv' => DetStep.next (match unwindReturn m blks k with
          | some (re, rb, _, m', fs, rctx, rk) => .running (.expr (.ret (.rval cv' k.topRetTy) fs) rctx []) re rb m' os rk
          | none => .returned cv' (m.freeStack blks) os)) (castVal m k.topRetTy _)) = _
       rw [htop, hnv]; simp [hcast1, hunw])
  · cases cv <;>
      (change (if rt.isVoid = true then _ else
        Option.map (fun cv' => DetStep.next (.returned cv' (((m.freeStack blks).freeStack callBlks).freeStack []) os))
          (castVal ((m.freeStack blks).freeStack callBlks) rt _)) = _
       rw [hnv]; simp [hcast2])

theorem wp_discard_void_exit {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {rv : ExprRes} {mods : ModSet} {env env0 : Env} {callBlks : List BlockId}
    {body : CStmt} {m : Mem} {os : OSState} {Φ : Val → Mem → OSState → Prop}
    (hΦ : Φ .void (((m.freeStack []).freeStack callBlks).freeStack []) os) :
    WP prog cfg ext n
      (.running (.expr (.ret rv []) .discard mods) env [] m os
        (.blockEnd env callBlks (.callFrame env0 [] .void body [] .returnVal (.stop .void)))) Φ := by
  refine WP.of_det (s' := .running (.stmt .nop) env [] m os
      (.blockEnd env callBlks (.callFrame env0 [] .void body [] .returnVal (.stop .void)))) ?_ ?_
  · cases rv with
    | lval _ _ _ => rfl
    | structVal _ _ => rfl
    | rval v _ => cases v <;> rfl
  refine WP.of_det (s' := .running (.stmt .nop) env callBlks (m.freeStack []) os
      (.callFrame env0 [] .void body [] .returnVal (.stop .void))) rfl ?_
  refine WP.of_det (s' := .running (.expr (.ret (.rval .void .void) []) .returnVal []) env0 []
      ((m.freeStack []).freeStack callBlks) os (.stop .void)) rfl ?_
  refine WP.of_det (s' := .returned .void (((m.freeStack []).freeStack callBlks).freeStack []) os) rfl ?_
  exact WP.ret hΦ

/-! ### Common Binary Comparison & Truthiness Helpers -/

theorem isTruthy_i32_one : isTruthy (.int .i32 1) = some true := by decide
theorem isTruthy_i32_zero : isTruthy (.int .i32 0) = some false := by decide

theorem applyBinary_u32_ne_const {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {ty : CTy}
    (hu : ty.unqual = .int .u32) (t : BitVec 32) (c : Nat) (hc : c < 256) :
    applyBinary cfg tags m .ne (.int .u32 t) ty (ofIntCast .i32 c) (.int .i32) =
      some (.int .i32 (if t == BitVec.ofNat 32 c then 0 else 1), .int .i32) := by
  have h1 : applyBinary cfg tags m .ne (.int .u32 t) ty (ofIntCast .i32 c) (.int .i32) =
      evalIntBinary .ne (.int .u32 t) (.int .i32 (BitVec.ofInt 32 (c : Int))) := by
    simp only [applyBinary, ofIntCast, CTy.isPtr, hu, CTy.unqual,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [h1]
  have h2 : evalIntBinary .ne (.int .u32 t) (.int .i32 (BitVec.ofInt 32 (c : Int))) =
      some (.int .i32 (if decide ((((BitVec.ofInt 32 (t.toNat : Int)).toNat : Int) !=
        ((BitVec.ofInt 32 (BitVec.ofInt 32 (c : Int)).toInt).toNat : Int)) = true) = true then 1 else 0), .int .i32) := rfl
  rw [h2]
  have hcTo : (BitVec.ofInt 32 (c : Int)).toInt = (c : Int) :=
    BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
  have hcNat : (BitVec.ofInt 32 (BitVec.ofInt 32 (c : Int)).toInt).toNat = c := by
    rw [hcTo, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega
  have htNat : (BitVec.ofInt 32 (t.toNat : Int)).toNat = t.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt t.isLt
  rw [hcNat, htNat]
  by_cases hteq : t = BitVec.ofNat 32 c
  · subst hteq
    have hc' : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
    simp [hc']
  · have hneNat : t.toNat ≠ c := fun h => hteq (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega))
    have hneInt : (t.toNat : Int) ≠ (c : Int) := by omega
    have hbf : (t == BitVec.ofNat 32 c) = false := beq_false_of_ne hteq
    simp [hneInt, hbf]

theorem applyBinary_u32_eq_const {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {ty : CTy}
    (hu : ty.unqual = .int .u32) (t : BitVec 32) (c : Nat) (hc : c < 256) :
    applyBinary cfg tags m .eq (.int .u32 t) ty (ofIntCast .i32 c) (.int .i32) =
      some (.int .i32 (if t == BitVec.ofNat 32 c then 1 else 0), .int .i32) := by
  have h1 : applyBinary cfg tags m .eq (.int .u32 t) ty (ofIntCast .i32 c) (.int .i32) =
      evalIntBinary .eq (.int .u32 t) (.int .i32 (BitVec.ofInt 32 (c : Int))) := by
    simp only [applyBinary, ofIntCast, CTy.isPtr, hu, CTy.unqual,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [h1]
  have h2 : evalIntBinary .eq (.int .u32 t) (.int .i32 (BitVec.ofInt 32 (c : Int))) =
      some (.int .i32 (if decide ((((BitVec.ofInt 32 (t.toNat : Int)).toNat : Int) ==
        ((BitVec.ofInt 32 (BitVec.ofInt 32 (c : Int)).toInt).toNat : Int)) = true) = true then 1 else 0), .int .i32) := rfl
  rw [h2]
  have hcTo : (BitVec.ofInt 32 (c : Int)).toInt = (c : Int) :=
    BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
  have hcNat : (BitVec.ofInt 32 (BitVec.ofInt 32 (c : Int)).toInt).toNat = c := by
    rw [hcTo, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega
  have htNat : (BitVec.ofInt 32 (t.toNat : Int)).toNat = t.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt t.isLt
  rw [hcNat, htNat]
  by_cases hteq : t = BitVec.ofNat 32 c
  · subst hteq
    have hc' : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
    simp [hc']
  · have hneNat : t.toNat ≠ c := fun h => hteq (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega))
    have hneInt : (t.toNat : Int) ≠ (c : Int) := by omega
    have hbf : (t == BitVec.ofNat 32 c) = false := beq_false_of_ne hteq
    simp [hneInt, hbf]

theorem applyBinary_u64_ne_zero {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} (bits : BitVec 64) :
    applyBinary cfg tags m .ne (.int .u64 bits) (CTy.flt .f64).decay (ofIntCast .i32 0) (.int .i32) =
      some (.int .i32 (if bits == 0 then 0 else 1), .int .i32) := by
  have h1 : applyBinary cfg tags m .ne (.int .u64 bits) (CTy.flt .f64).decay (ofIntCast .i32 0) (.int .i32) =
      evalIntBinary .ne (.int .u64 bits) (.int .i32 (BitVec.ofInt 32 0)) := by
    simp only [applyBinary, ofIntCast, CTy.decay, CTy.isPtr, CTy.unqual,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [h1]
  have h2 : evalIntBinary .ne (.int .u64 bits) (.int .i32 (BitVec.ofInt 32 0)) =
      some (.int .i32 (if decide ((((BitVec.ofInt 64 (bits.toNat : Int)).toNat : Int) !=
        ((BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toNat : Int)) = true) = true then 1 else 0), .int .i32) := rfl
  rw [h2]
  have h0 : (BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toNat = 0 := by decide
  have hb' : (BitVec.ofInt 64 (bits.toNat : Int)).toNat = bits.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bits.isLt
  rw [h0, hb']
  by_cases hbeq : bits = 0
  · subst hbeq; rfl
  · have hneNat : bits.toNat ≠ 0 := fun h => hbeq (BitVec.eq_of_toNat_eq h)
    have hne0 : bits ≠ 0#64 := hbeq
    simp [hneNat, hne0]

theorem applyBinary_i32_lt_zero {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} (idx : BitVec 32) :
    applyBinary cfg tags m .lt (.int .i32 idx) (CTy.int .i32).decay (ofIntCast .i32 0) (.int .i32) =
      some (.int .i32 (if idx.toInt < 0 then 1 else 0), .int .i32) := by
  have h1 : applyBinary cfg tags m .lt (.int .i32 idx) (CTy.int .i32).decay (ofIntCast .i32 0) (.int .i32) =
      evalIntBinary .lt (.int .i32 idx) (.int .i32 (BitVec.ofInt 32 0)) := by
    simp only [applyBinary, ofIntCast, CTy.decay, CTy.isPtr, CTy.unqual,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [h1]
  have h2 : evalIntBinary .lt (.int .i32 idx) (.int .i32 (BitVec.ofInt 32 0)) =
      some (.int .i32 (if decide ((BitVec.ofInt 32 idx.toInt).toInt <
        (BitVec.ofInt 32 (BitVec.ofInt 32 0).toInt).toInt) = true then 1 else 0), .int .i32) := rfl
  rw [h2]
  have h0 : (BitVec.ofInt 32 (BitVec.ofInt 32 0).toInt).toInt = 0 := by decide
  rw [BitVec.ofInt_toInt, h0]
  by_cases h : idx.toInt < 0 <;> simp [h]

theorem applyBinary_i32_ge_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} (a b : BitVec 32) :
    applyBinary cfg tags m .ge (.int .i32 a) (CTy.int .i32).decay (.int .i32 b) (CTy.int .i32).decay =
      some (.int .i32 (if a.toInt ≥ b.toInt then 1 else 0), .int .i32) := by
  have h1 : applyBinary cfg tags m .ge (.int .i32 a) (CTy.int .i32).decay (.int .i32 b) (CTy.int .i32).decay =
      evalIntBinary .ge (.int .i32 a) (.int .i32 b) := by
    simp only [applyBinary, CTy.decay, CTy.isPtr, CTy.unqual,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [h1]
  have h2 : evalIntBinary .ge (.int .i32 a) (.int .i32 b) =
      some (.int .i32 (if decide ((BitVec.ofInt 32 a.toInt).toInt ≥
        (BitVec.ofInt 32 b.toInt).toInt) = true then 1 else 0), .int .i32) := rfl
  rw [h2, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  by_cases h : b.toInt ≤ a.toInt <;> simp [h]

/-- Write a pointer value to a newly allocated 8-byte aligned stack slot at offset 0. -/
theorem writeVal_readVal_stack_ptr {tags : TypeEnv} {m : Mem} {el : CTy} {ba : UInt64} {v : Val}
    (hba : ba.toNat % 8 = 0) (hv : v = .null ∨ ∃ pb po, v = .ptr pb po) :
    ∃ m2,
      Sem.writeVal (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).2
        (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 (.ptr el) v = some m2 ∧
      Sem.readVal tags m2 (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 (.ptr el) = some v ∧
      m2.nextBlock = m.nextBlock + 1 ∧
      (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 = m.nextBlock ∧
      (∀ x, x ≠ (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 → m2.blocks x = m.blocks x) := by
  let p := m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba
  change ∃ m2, Sem.writeVal p.2 p.1 0 (.ptr el) v = some m2 ∧ Sem.readVal tags m2 p.1 0 (.ptr el) = some v ∧
    m2.nextBlock = m.nextBlock + 1 ∧ p.1 = m.nextBlock ∧ (∀ x, x ≠ p.1 → m2.blocks x = m.blocks x)
  have hbid : p.1 = m.nextBlock := rfl
  let blk1 : Block := ⟨8, 8, .rw, .stack, ba, fun _ => .undef, by decide, by decide, hba⟩
  have hb1 : p.2.blocks p.1 = some blk1 := by simp [p, Mem.alloc, blk1]
  have hal8 : Mem.isAligned blk1 0 8 = true := mem_isAligned_zero blk1
  have hne1 : ∀ x, x ≠ p.1 → p.2.blocks x = m.blocks x := fun x hx => by
    have hne : x ≠ m.nextBlock := hbid ▸ hx
    have hf : (x == m.nextBlock) = false := beq_false_of_ne hne
    change (if (x == m.nextBlock) = true then _ else m.blocks x) = m.blocks x
    simp [hf]
  rcases hv with rfl | ⟨pb, po, rfl⟩
  · have hin : Mem.inBounds blk1 0 Mem.encodeNull.length = true := by
      rw [encodeNull_length, inBounds_iff]; exact ⟨by decide, by change (0 : Int).toNat + 8 ≤ 8; omega⟩
    obtain ⟨m2, hw⟩ := writeBytes_eq_some hb1 rfl hin
    obtain ⟨blk2, hb2, hal8'⟩ := writeBytes_blocks_isAligned_zero (a := 8) hb1 hw rfl
    have hrd : m2.readBytes p.1 0 8 = some Mem.encodeNull := by
      have := readBytes_writeBytes_same hb1 hw; rwa [encodeNull_length] at this
    refine ⟨m2, ?_, ?_, writeBytes_nextBlock_eq hw, hbid, fun x hx => (writeBytes_blocks_ne hw hx).trans (hne1 x hx)⟩
    · unfold Sem.writeVal; simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb1, CTy.unqual, hal8, hw]
    · unfold Sem.readVal
      simp only [CTy.unqual, bind, Option.bind, hb2, hal8', guard_true, hrd, decodePtr_encodeNull, pure, Pure.pure]
  · have hin : Mem.inBounds blk1 0 (Mem.encodePtr pb po).length = true := by
      rw [encodePtr_length, inBounds_iff]; exact ⟨by decide, by change (0 : Int).toNat + 8 ≤ 8; omega⟩
    obtain ⟨m2, hw⟩ := writeBytes_eq_some hb1 rfl hin
    obtain ⟨blk2, hb2, hal8'⟩ := writeBytes_blocks_isAligned_zero (a := 8) hb1 hw rfl
    have hrd : m2.readBytes p.1 0 8 = some (Mem.encodePtr pb po) := by
      have := readBytes_writeBytes_same hb1 hw; rwa [encodePtr_length] at this
    refine ⟨m2, ?_, ?_, writeBytes_nextBlock_eq hw, hbid, fun x hx => (writeBytes_blocks_ne hw hx).trans (hne1 x hx)⟩
    · unfold Sem.writeVal; simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb1, CTy.unqual, hal8, hw]
    · unfold Sem.readVal
      simp only [CTy.unqual, bind, Option.bind, hb2, hal8', guard_true, hrd, decodePtr_encodePtr, pure, Pure.pure]

/-- Write an `int32` value to a newly allocated 4-byte aligned stack slot at offset 0. -/
theorem writeVal_readVal_stack_i32 {tags : TypeEnv} {m : Mem} {ba : UInt64} {bv : BitVec 32}
    (hba : ba.toNat % 4 = 0) :
    ∃ m2,
      Sem.writeVal (m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).2
        (m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 (.int .i32) (.int .i32 bv) = some m2 ∧
      Sem.readVal tags m2 (m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 (.int .i32) = some (.int .i32 bv) ∧
      m2.nextBlock = m.nextBlock + 1 ∧
      (m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 = m.nextBlock ∧
      (∀ x, x ≠ (m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 → m2.blocks x = m.blocks x) := by
  let p := m.alloc 4 4 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba
  change ∃ m2, Sem.writeVal p.2 p.1 0 (.int .i32) (.int .i32 bv) = some m2 ∧
    Sem.readVal tags m2 p.1 0 (.int .i32) = some (.int .i32 bv) ∧
    m2.nextBlock = m.nextBlock + 1 ∧ p.1 = m.nextBlock ∧ (∀ x, x ≠ p.1 → m2.blocks x = m.blocks x)
  have hbid : p.1 = m.nextBlock := rfl
  let blk1 : Block := ⟨4, 4, .rw, .stack, ba, fun _ => .undef, by decide, by decide, hba⟩
  have hb1 : p.2.blocks p.1 = some blk1 := by simp [p, Mem.alloc, blk1]
  have hal4 : Mem.isAligned blk1 0 IntKind.i32.align = true := mem_isAligned_zero blk1
  have hne1 : ∀ x, x ≠ p.1 → p.2.blocks x = m.blocks x := fun x hx => by
    have hne : x ≠ m.nextBlock := hbid ▸ hx
    have hf : (x == m.nextBlock) = false := beq_false_of_ne hne
    change (if (x == m.nextBlock) = true then _ else m.blocks x) = m.blocks x
    simp [hf]
  have hlen4 : (Mem.encodeInt .i32 bv).length = 4 := encodeInt_length .i32 bv
  have hin : Mem.inBounds blk1 0 (Mem.encodeInt .i32 bv).length = true := by
    rw [hlen4, inBounds_iff]; exact ⟨by decide, by change (0 : Int).toNat + 4 ≤ 4; omega⟩
  obtain ⟨m2, hw⟩ := writeBytes_eq_some hb1 rfl hin
  obtain ⟨blk2, hb2, hal4'⟩ := writeBytes_blocks_isAligned_zero hb1 hw (show blk1.align = IntKind.i32.align from rfl)
  have hrd : m2.readBytes p.1 0 IntKind.i32.bytes = some (Mem.encodeInt .i32 bv) := by
    have := readBytes_writeBytes_same hb1 hw
    have h4 : IntKind.i32.bytes = 4 := rfl
    rw [h4, ← hlen4]; exact this
  have hbv : BitVec.ofInt 32 bv.toInt = bv := BitVec.ofInt_toInt
  refine ⟨m2, ?_, ?_, writeBytes_nextBlock_eq hw, hbid, fun x hx => (writeBytes_blocks_ne hw hx).trans (hne1 x hx)⟩
  · unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb1, CTy.unqual,
      CTy.intKind?, hal4, valAsInt?, IntKind.signed, ↓reduceIte, IntKind.bits, hbv, hw]
  · unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hb2, hal4', guard_true, hrd, pure, Pure.pure]
    rw [decodeInt_encodeInt .i32 bv]

theorem pushCallParams_ptr_step {tags : TypeEnv} {m : Mem} {base : Nat → UInt64} {idx : Nat}
    {nm : String} {el : CTy} {v : Val} {rest : List (Param × Val)} {env : Env} {blks : List BlockId}
    {outEnv : Env} {outBlks : List BlockId} {outM : Mem}
    (hv : v = .null ∨ ∃ pb po, v = .ptr pb po)
    (hp : pushCallParams tags m base idx (({ name := nm, ty := .ptr el }, v) :: rest) env blks =
      some (outEnv, outBlks, outM)) :
    ∃ bid m2, bid = m.nextBlock ∧ m2.nextBlock = m.nextBlock + 1 ∧
      Sem.readVal tags m2 bid 0 (.ptr el) = some v ∧
      (∀ x, x ≠ bid → m2.blocks x = m.blocks x) ∧
      pushCallParams tags m2 base (idx + 1) rest ((nm, bid, .ptr el) :: env) (bid :: blks) =
        some (outEnv, outBlks, outM) := by
  unfold pushCallParams at hp
  have hsz : max 1 (sizeofTy tags (.ptr el)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal : max 1 (alignofTy tags (.ptr el)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz, hal, CTy.stripConst] at hp
  split at hp
  · split at hp
    · split at hp
      · next _ _ hba =>
        obtain ⟨m2, hwr, hrd, hnb, hbid, hne⟩ := writeVal_readVal_stack_ptr (tags := tags) (el := el) hba hv
        rw [hwr] at hp
        exact ⟨_, m2, hbid, hnb, hrd, hne, hp⟩
      · cases hp
    · cases hp
  · cases hp

theorem pushCallParams_i32_step {tags : TypeEnv} {m : Mem} {base : Nat → UInt64} {idx : Nat}
    {nm : String} {bv : BitVec 32} {rest : List (Param × Val)} {env : Env} {blks : List BlockId}
    {outEnv : Env} {outBlks : List BlockId} {outM : Mem}
    (hp : pushCallParams tags m base idx (({ name := nm, ty := .int .i32 }, .int .i32 bv) :: rest) env blks =
      some (outEnv, outBlks, outM)) :
    ∃ bid m2, bid = m.nextBlock ∧ m2.nextBlock = m.nextBlock + 1 ∧
      Sem.readVal tags m2 bid 0 (.int .i32) = some (.int .i32 bv) ∧
      (∀ x, x ≠ bid → m2.blocks x = m.blocks x) ∧
      pushCallParams tags m2 base (idx + 1) rest ((nm, bid, .int .i32) :: env) (bid :: blks) =
        some (outEnv, outBlks, outM) := by
  unfold pushCallParams at hp
  have hsz : max 1 (sizeofTy tags (.int .i32)) = 4 := by unfold sizeofTy sizeofAux; rfl
  have hal : max 1 (alignofTy tags (.int .i32)) = 4 := by unfold alignofTy alignofAux; rfl
  simp only [hsz, hal, CTy.stripConst] at hp
  split at hp
  · split at hp
    · split at hp
      · next _ _ hba =>
        obtain ⟨m2, hwr, hrd, hnb, hbid, hne⟩ := writeVal_readVal_stack_i32 (tags := tags) (bv := bv) hba
        rw [hwr] at hp
        exact ⟨_, m2, hbid, hnb, hrd, hne, hp⟩
      · cases hp
    · cases hp
  · cases hp

theorem pushCallParams_ptr_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm : String} {el : CTy} {v : Val} {env : Env} {blks : List BlockId}
    (hv : v = .null ∨ ∃ pb po, v = .ptr pb po) :
    ∃ base callEnv callBlks m2,
      pushCallParams tags m base idx [({ name := nm, ty := .ptr el }, v)] env blks =
      some (callEnv, callBlks, m2) := by
  refine ⟨fun _ => 0, ?_⟩
  unfold pushCallParams
  have hsz : max 1 (sizeofTy tags (.ptr el)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal : max 1 (alignofTy tags (.ptr el)) = 8 := by simp [alignofTy, alignofAux]
  have hba : (0 : UInt64).toNat % 8 = 0 := by decide
  simp only [hsz, hal, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba, ↓reduceDIte]
  obtain ⟨m2, hwr, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m) (el := el) hba hv
  rw [hwr]; exact ⟨_, _, m2, rfl⟩

theorem pushCallParams_ptr2_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm1 nm2 : String} {el1 el2 : CTy} {v1 v2 : Val} {env : Env} {blks : List BlockId}
    (hv1 : v1 = .null ∨ ∃ pb po, v1 = .ptr pb po)
    (hv2 : v2 = .null ∨ ∃ pb po, v2 = .ptr pb po) :
    ∃ base e' bs' m', pushCallParams tags m base idx
      [({ name := nm1, ty := .ptr el1 }, v1), ({ name := nm2, ty := .ptr el2 }, v2)] env blks =
      some (e', bs', m') := by
  refine ⟨fun _ => 0, ?_⟩
  unfold pushCallParams
  have hsz1 : max 1 (sizeofTy tags (.ptr el1)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal1 : max 1 (alignofTy tags (.ptr el1)) = 8 := by simp [alignofTy, alignofAux]
  have hba : (0 : UInt64).toNat % 8 = 0 := by decide
  simp only [hsz1, hal1, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba, ↓reduceDIte]
  obtain ⟨m1, hwr1, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m) (el := el1) hba hv1
  rw [hwr1]; simp only [Option.bind]
  have hsz2 : max 1 (sizeofTy tags (.ptr el2)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal2 : max 1 (alignofTy tags (.ptr el2)) = 8 := by simp [alignofTy, alignofAux]
  unfold pushCallParams
  simp only [hsz2, hal2, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba, ↓reduceDIte]
  obtain ⟨m2, hwr2, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m1) (el := el2) hba hv2
  rw [hwr2]; exact ⟨_, _, m2, rfl⟩

theorem pushCallParams_ptr_i32_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm1 nm2 : String} {el1 : CTy} {v1 : Val} {bv2 : BitVec 32} {env : Env} {blks : List BlockId}
    (hv1 : v1 = .null ∨ ∃ pb po, v1 = .ptr pb po) :
    ∃ base e' bs' m', pushCallParams tags m base idx
      [({ name := nm1, ty := .ptr el1 }, v1), ({ name := nm2, ty := .int .i32 }, .int .i32 bv2)] env blks =
      some (e', bs', m') := by
  refine ⟨fun _ => 0, ?_⟩
  unfold pushCallParams
  have hsz1 : max 1 (sizeofTy tags (.ptr el1)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal1 : max 1 (alignofTy tags (.ptr el1)) = 8 := by simp [alignofTy, alignofAux]
  have hba8 : (0 : UInt64).toNat % 8 = 0 := by decide
  have hba4 : (0 : UInt64).toNat % 4 = 0 := by decide
  simp only [hsz1, hal1, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m1, hwr1, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m) (el := el1) hba8 hv1
  rw [hwr1]; simp only [Option.bind]
  unfold pushCallParams
  have hsz2 : max 1 (sizeofTy tags (.int .i32)) = 4 := by unfold sizeofTy sizeofAux; rfl
  have hal2 : max 1 (alignofTy tags (.int .i32)) = 4 := by unfold alignofTy alignofAux; rfl
  simp only [hsz2, hal2, CTy.stripConst, show (4 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 4 by decide, hba4, ↓reduceDIte]
  obtain ⟨m2, hwr2, _, _, _, _⟩ := writeVal_readVal_stack_i32 (tags := tags) (m := m1) (bv := bv2) hba4
  rw [hwr2]; exact ⟨_, _, m2, rfl⟩

/-- Transport `readBytes` across block equality. -/
theorem readBytes_of_block_eq {m m' : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (heq : m'.blocks b = m.blocks b) :
    m'.readBytes b off n = m.readBytes b off n := by
  unfold Mem.readBytes; rw [heq]

/-- Transport `readVal` across block equality. -/
theorem readVal_of_block_eq' {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (heq : m'.blocks b = m.blocks b) :
    Sem.readVal tags m' b off ty = Sem.readVal tags m b off ty := by
  unfold Sem.readVal
  cases ty.unqual <;> simp [heq, readBytes_of_block_eq heq]

/-- Transport `readField?` across block equality. -/
theorem readField_of_block_eq {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {st fld : String} (heq : m'.blocks b = m.blocks b) :
    readField? tags m' (.ptr b off) st fld = readField? tags m (.ptr b off) st fld := by
  unfold readField?
  cases fieldLayout? tags (.structTy st) fld with
  | none => rfl
  | some p => exact readVal_of_block_eq' heq

/-- Direct loop-free `parseurlExt` bridge with empty external set (`emptyExt`), proving `Safe`,
`TerminatesSafely`, `ValHasCTy`, `Post`, `LogEffect`, `FramePreserved`, and `LogGlobals`. -/
theorem amf_direct_bridge {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {fnName : String} {fn : FnDef} {args : List Val} {allowed : BlockSet}
    {retTy : CTy} {Post : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hdisj : ∀ b, allowed b → ¬ LibGlobals os0.errnoBlk m0 b)
    (hfn : baseProg.fns fnName = some fn)
    (hproto : baseProg.fnProtos fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hbodyOk : stmtOk (fun _ => false) fn.body = true)
    (hwp : ∀ n s,
      callState prog env m os fnName args = some s →
      stepDet prog strict s =
        some (.callFn fnName (.fnPtr fn.retTy (fn.params.map (·.ty)) false)
          (args.map (·, .void)) [] .returnVal env [] m os (.stop fn.retTy)) →
      WP prog strict emptyExt n s
        (fun rv m' os' =>
          (m.nextBlock ≤ m'.nextBlock ∧
           ∀ b, (m.blocks b).isSome → ¬ allowed b → m'.blocks b = m.blocks b) ∧
          ValHasCTy retTy rv ∧
          Post rv m' os'))
    (h1 : fnName ≠ "RTMP_LogSetOutput") (h2 : fnName ≠ "RTMP_LogSetLevel")
    (h3 : fnName ≠ "RTMP_LogSetCallback") (h4 : fnName ≠ "RTMP_LogGetLevel") :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy retTy rv ∧
        Post rv m' os' ∧
        LogEffect prog.tags env m m' fnName args rv ∧
        FramePreserved m m' (fun b => LogModified env fnName b ∨ allowed b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨_, _, hfns, hprotos, _, _, _, _, _, _⟩ := hInit
  have hfn' : prog.fns fnName = some fn := hfns ▸ hfn
  have hproto' : prog.fnProtos fnName = some (fn.retTy, fn.params.map (·.ty), false) := hprotos ▸ hproto
  obtain ⟨s, hs, hd⟩ := stepDet_callState_eq (cfg := strict) (env := env) (m := m) (os := os) (args := args) hproto'
  have hre : restrictExt parseurlExt [] = emptyExt := restrictExt_parseurl_nil
  have hwp' : ∀ n, WP prog strict (restrictExt parseurlExt []) n s
      (fun rv m' os' => PCMSt m' pemp (frameHalfPCM m allowed) ∧ ValHasCTy retTy rv ∧ Post rv m' os') := by
    intro n
    rw [hre]
    exact (hwp n s hs hd).mono fun rv m' os' ⟨⟨hnb, heq⟩, hvt, hP⟩ =>
      ⟨pcmSt_emp_frameHalf_of_eq hnb heq, hvt, hP⟩
  obtain ⟨hsafe, hres⟩ := adequacy_frameHalf_restrict_ext hd
    (hre.symm ▸ emptyExt_oob) (hre.symm ▸ emptyExt_newBlocksOk allowed) hwp'
  have hterm : TerminatesSafely prog strict parseurlExt s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn' hbodyOk
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, ⟨hvt, hP⟩, hFr⟩ := hres rv m' os' hstar
  exact ⟨hvt, hP, logEffect_amf_trivial h1 h2 h3 h4,
    framePreserved_weaken_right hFr,
    logGlobals_preserved_of_frame hlg hFr hdisj hdbg⟩

theorem castVal_u32_self {m : Mem} {ty : CTy} (hu : ty.unqual = .int .u32) (bv : BitVec 32) :
    castVal m ty (.int .u32 bv) = some (.int .u32 bv) := by
  unfold castVal ofIntCast
  rw [hu]
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits,
    BitVec.ofInt_natCast]
  congr 2; apply BitVec.eq_of_toNat_eq; simp

theorem castVal_i32_self {m : Mem} (bv : BitVec 32) :
    castVal m (.int .i32) (.int .i32 bv) = some (.int .i32 bv) := by
  unfold castVal ofIntCast
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits]
  exact congrArg (fun x => some (Val.int .i32 x)) (BitVec.ofInt_toInt (x := bv))

theorem castVal_f64_u64 {m : Mem} (bv : BitVec 64) :
    castVal m (.flt .f64) (.int .u64 bv) = some (.int .u64 bv) := by
  unfold castVal
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  congr 2; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bv.isLt

theorem lt_next_ne {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    b ≠ m.nextBlock := Nat.ne_of_lt (C99.Proof.lt_nextBlock_of_some hb)

theorem lt_next_ne_succ {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    b ≠ m.nextBlock + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt (C99.Proof.lt_nextBlock_of_some hb))

theorem isSome_ne_next {m : Mem} {b : BlockId} (h : (m.blocks b).isSome) :
    b ≠ m.nextBlock := by
  cases hb : m.blocks b with
  | none => rw [hb] at h; cases h
  | some blk => exact lt_next_ne hb

theorem isSome_ne_next_succ {m : Mem} {b : BlockId} (h : (m.blocks b).isSome) :
    b ≠ m.nextBlock + 1 := by
  cases hb : m.blocks b with
  | none => rw [hb] at h; cases h
  | some blk => exact lt_next_ne_succ hb

theorem readBytes_of_inBounds {m : Mem} {b : BlockId} {off : Int64} {blk : Block} {n : Nat}
    (hb : m.blocks b = some blk) (hin : Mem.inBounds blk off n = true) :
    ∃ bs, m.readBytes b off n = some bs ∧ bs.length = n := by
  refine ⟨(List.range n).map fun i => blk.bytes (off.toInt.toNat + i), ?_, by simp⟩
  unfold Mem.readBytes
  simp only [hb, hin, guard_true, bind, Option.bind, pure, Pure.pure]

/-! ## 2. `AMFProp_GetType` -/

theorem getType_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMFProp_GetType_contract.paramTys.length)
    (hpre : AMFProp_GetType_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMFProp_GetType" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMFProp_GetType_contract.retTy rv ∧
        AMFProp_GetType_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMFProp_GetType" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMFProp_GetType" b ∨
          AMFProp_GetType_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨prop, rfl⟩ : ∃ a, args = [a] := by
    rcases args with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases hlen
  obtain ⟨⟨bp, op, blkp, rfl, hbp, _, _⟩, (t : BitVec 32), hrt⟩ := hpre
  have htags := hInit.1
  have hco : coerceCallArgs m (amfTU_fn_AMFProp_GetType.params.map (·.ty)) false
      [(.ptr bp op, .void)] = some [.ptr bp op] := by
    simp [amfTU_fn_AMFProp_GetType, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine amf_direct_bridge hInit hdbg hlg (fun _ h => False.elim h)
    fn_AMFProp_GetType proto_AMFProp_GetType (by cbv) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro n s _ hd
  refine wp_call_internal hd (hInit.2.2.1 ▸ fn_AMFProp_GetType) hco
    (pushCallParams_ptr_exists (Or.inr ⟨bp, op, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bid, m2, hbid, hnb, hrdP, hne2, hpush'⟩ :=
    pushCallParams_ptr_step (el := amfPropTy) (Or.inr ⟨bp, op, rfl⟩) hpush
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m2 = m1 := by
    simpa [pushCallParams] using hpush'
  have hbp_ne : bp ≠ bid := hbid ▸ lt_next_ne hbp
  have hrt2 : Sem.readVal prog.tags m2 bp (Int64.ofInt (op.toInt + 16)) amfDataTypeTy = some (.int .u32 t) := by
    rw [readVal_of_block_eq' (hne2 bp hbp_ne)]
    simpa [readField?, htags, field_AMFProp_type] using hrt
  have hfl : fieldLayout? prog.tags amfPropTy "p_type" = some (16, amfDataTypeTy) := by
    rw [htags]; exact field_AMFProp_type
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl ?_))
  refine wp_var_rval (by simp [List.lookup]) trivial hrdP ?_
  refine wp_arrow_rval rfl hfl trivial hrt2 ?_
  refine wp_return_val_top rfl rfl rfl (castVal_u32_self rfl t) (castVal_u32_self rfl t)
    ⟨⟨by simp only [freeStack_nextBlock]; exact le_nextBlock_succ hnb, fun b hb _ => ?_⟩, ⟨t, rfl⟩, ?_⟩
  · have hne : b ≠ bid := hbid ▸ isSome_ne_next hb
    rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne]),
      freeStack_blocks_of_not_mem (by simp), hne2 b hne]
  · have hbeq : (((m2.freeStack []).freeStack [bid]).freeStack []).blocks bp = m.blocks bp := by
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbp_ne]),
        freeStack_blocks_of_not_mem (by simp), hne2 bp hbp_ne]
    simp only [AMFProp_GetType_contract, AmfPropGetTypePost]
    rw [readField_of_block_eq hbeq]; exact hrt

/-! ## 3. `AMFProp_IsValid` -/

theorem isValid_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMFProp_IsValid_contract.paramTys.length)
    (hpre : AMFProp_IsValid_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMFProp_IsValid" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMFProp_IsValid_contract.retTy rv ∧
        AMFProp_IsValid_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMFProp_IsValid" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMFProp_IsValid" b ∨
          AMFProp_IsValid_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨prop, rfl⟩ : ∃ a, args = [a] := by
    rcases args with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases hlen
  obtain ⟨⟨bp, op, blkp, rfl, hbp, _, _⟩, (t : BitVec 32), hrt⟩ := hpre
  have htags := hInit.1
  have hgenv := hInit.2.1
  have hstat := hInit.2.2.2.2.1
  have hno := hInit.2.2.2.2.2.2.1
  have hco : coerceCallArgs m (amfTU_fn_AMFProp_IsValid.params.map (·.ty)) false
      [(.ptr bp op, .void)] = some [.ptr bp op] := by
    simp [amfTU_fn_AMFProp_IsValid, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine amf_direct_bridge hInit hdbg hlg (fun _ h => False.elim h)
    fn_AMFProp_IsValid proto_AMFProp_IsValid (by cbv) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro n s _ hd
  refine wp_call_internal hd (hInit.2.2.1 ▸ fn_AMFProp_IsValid) hco
    (pushCallParams_ptr_exists (Or.inr ⟨bp, op, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bid, m2, hbid, hnb, hrdP, hne2, hpush'⟩ :=
    pushCallParams_ptr_step (el := amfPropTy) (Or.inr ⟨bp, op, rfl⟩) hpush
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m2 = m1 := by
    simpa [pushCallParams] using hpush'
  have hbp_ne : bp ≠ bid := hbid ▸ lt_next_ne hbp
  have hrt2 : Sem.readVal prog.tags m2 bp (Int64.ofInt (op.toInt + 16)) amfDataTypeTy = some (.int .u32 t) := by
    rw [readVal_of_block_eq' (hne2 bp hbp_ne)]
    simpa [readField?, htags, field_AMFProp_type] using hrt
  have hfl : fieldLayout? prog.tags amfPropTy "p_type" = some (16, amfDataTypeTy) := by
    rw [htags]; exact field_AMFProp_type
  have hlu_inv : (("prop", bid, .ptr amfPropTy) :: (prog.fnStatics "AMFProp_IsValid" ++ prog.globalEnv)).lookup "AMF_INVALID" = none := by
    rw [hstat, List.nil_append, hgenv]
    have h1 : ("AMF_INVALID" == "prop") = false := by decide
    simp only [List.lookup, h1]
    exact hno "AMF_INVALID" (by decide)
  have henum : enumConst? prog.tags "AMF_INVALID" = some 255 := by rw [htags]; exact enumConst_AMF_INVALID
  have hbin := applyBinary_u32_ne_const (cfg := strict) (tags := prog.tags) (m := m2) (ty := amfDataTypeTy.decay)
    rfl t 255 (by decide)
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  refine wp_var_rval (by simp [List.lookup]) trivial hrdP ?_
  refine wp_arrow_rval rfl hfl trivial hrt2 ?_
  refine WP.of_exprPure rfl ?_
  refine wp_var_enum hlu_inv henum ?_
  refine wp_bin_rval hbin ?_
  refine wp_return_val_top rfl rfl rfl (castVal_i32_self _) (castVal_i32_self _)
    ⟨⟨by simp only [freeStack_nextBlock]; exact le_nextBlock_succ hnb, fun b hb _ => ?_⟩, ⟨_, rfl⟩, ?_⟩
  · have hne : b ≠ bid := hbid ▸ isSome_ne_next hb
    rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne]),
      freeStack_blocks_of_not_mem (by simp), hne2 b hne]
  · have hbeq : (((m2.freeStack []).freeStack [bid]).freeStack []).blocks bp = m.blocks bp := by
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbp_ne]),
        freeStack_blocks_of_not_mem (by simp), hne2 bp hbp_ne]
    simp only [AMFProp_IsValid_contract, AmfPropIsValidPost]
    refine ⟨t, ?_, ?_⟩
    · rw [readField_of_block_eq hbeq]; exact hrt
    · change Int32.ofBitVec (if (t == 255#32) = true then 0 else 1) = if (t == 255#32) = true then 0 else 1
      by_cases h : (t == 255#32) = true <;> (simp only [h, ↓reduceIte]; rfl)

/-! ## 4. `AMFProp_GetNumber` -/

theorem getNumber_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMFProp_GetNumber_contract.paramTys.length)
    (hpre : AMFProp_GetNumber_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMFProp_GetNumber" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMFProp_GetNumber_contract.retTy rv ∧
        AMFProp_GetNumber_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMFProp_GetNumber" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMFProp_GetNumber" b ∨
          AMFProp_GetNumber_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨prop, rfl⟩ : ∃ a, args = [a] := by
    rcases args with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases hlen
  obtain ⟨⟨bp, op, blkp, rfl, hbp, hinp, _⟩, bits, bp', op', heqp, hrn⟩ := hpre
  cases heqp
  have htags := hInit.1
  have hco : coerceCallArgs m (amfTU_fn_AMFProp_GetNumber.params.map (·.ty)) false
      [(.ptr bp op, .void)] = some [.ptr bp op] := by
    simp [amfTU_fn_AMFProp_GetNumber, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine amf_direct_bridge hInit hdbg hlg (fun _ h => False.elim h)
    fn_AMFProp_GetNumber proto_AMFProp_GetNumber (by cbv) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro n s _ hd
  refine wp_call_internal hd (hInit.2.2.1 ▸ fn_AMFProp_GetNumber) hco
    (pushCallParams_ptr_exists (Or.inr ⟨bp, op, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bid, m2, hbid, hnb, hrdP, hne2, hpush'⟩ :=
    pushCallParams_ptr_step (el := amfPropTy) (Or.inr ⟨bp, op, rfl⟩) hpush
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m2 = m1 := by
    simpa [pushCallParams] using hpush'
  have hbp_ne : bp ≠ bid := hbid ▸ lt_next_ne hbp
  have hfl1 : fieldLayout? prog.tags amfPropTy "p_vu" = some (24, pvuUnionTy) := by
    rw [htags]; exact field_AMFProp_vu
  have hfl2 : fieldLayout? prog.tags pvuUnionTy "p_number" = some (0, .flt .f64) := by
    rw [htags]; exact field_pvu_number
  have hrn2 : Sem.readVal prog.tags m2 bp (Int64.ofInt ((Int64.ofInt (op.toInt + (24 : Nat))).toInt + (0 : Nat))) (.flt .f64) =
      some (.int .u64 bits) := by
    rw [int64_ofInt_add_zero, show ((24 : Nat) : Int) = 24 from rfl, readVal_of_block_eq' (hne2 bp hbp_ne)]; exact hrn
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  refine wp_var_rval (by simp [List.lookup]) trivial hrdP ?_
  refine wp_arrow_lval rfl hfl1 ?_
  refine wp_member_rval hfl2 trivial hrn2 ?_
  refine wp_return_val_top rfl rfl rfl (castVal_f64_u64 bits) (castVal_f64_u64 bits)
    ⟨⟨by simp only [freeStack_nextBlock]; exact le_nextBlock_succ hnb, fun b hb _ => ?_⟩, trivial, ?_⟩
  · have hne : b ≠ bid := hbid ▸ isSome_ne_next hb
    rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne]),
      freeStack_blocks_of_not_mem (by simp), hne2 b hne]
  · have hbeq : (((m2.freeStack []).freeStack [bid]).freeStack []).blocks bp = m.blocks bp := by
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbp_ne]),
        freeStack_blocks_of_not_mem (by simp), hne2 bp hbp_ne]
    refine ⟨bits, ⟨bp, op, rfl, ?_⟩, rfl⟩
    rw [readVal_of_block_eq' hbeq]; exact hrn

/-! ## 5. `AMFProp_GetBoolean` -/

theorem getBoolean_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMFProp_GetBoolean_contract.paramTys.length)
    (hpre : AMFProp_GetBoolean_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMFProp_GetBoolean" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMFProp_GetBoolean_contract.retTy rv ∧
        AMFProp_GetBoolean_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMFProp_GetBoolean" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMFProp_GetBoolean" b ∨
          AMFProp_GetBoolean_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨prop, rfl⟩ : ∃ a, args = [a] := by
    rcases args with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases hlen
  obtain ⟨⟨bp, op, blkp, rfl, hbp, hinp, _⟩, bits, bp', op', heqp, hrn⟩ := hpre
  cases heqp
  have htags := hInit.1
  have hco : coerceCallArgs m (amfTU_fn_AMFProp_GetBoolean.params.map (·.ty)) false
      [(.ptr bp op, .void)] = some [.ptr bp op] := by
    simp [amfTU_fn_AMFProp_GetBoolean, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine amf_direct_bridge hInit hdbg hlg (fun _ h => False.elim h)
    fn_AMFProp_GetBoolean proto_AMFProp_GetBoolean (by cbv) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro n s _ hd
  refine wp_call_internal hd (hInit.2.2.1 ▸ fn_AMFProp_GetBoolean) hco
    (pushCallParams_ptr_exists (Or.inr ⟨bp, op, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bid, m2, hbid, hnb, hrdP, hne2, hpush'⟩ :=
    pushCallParams_ptr_step (el := amfPropTy) (Or.inr ⟨bp, op, rfl⟩) hpush
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m2 = m1 := by
    simpa [pushCallParams] using hpush'
  have hbp_ne : bp ≠ bid := hbid ▸ lt_next_ne hbp
  have hfl1 : fieldLayout? prog.tags amfPropTy "p_vu" = some (24, pvuUnionTy) := by
    rw [htags]; exact field_AMFProp_vu
  have hfl2 : fieldLayout? prog.tags pvuUnionTy "p_number" = some (0, .flt .f64) := by
    rw [htags]; exact field_pvu_number
  have hrn2 : Sem.readVal prog.tags m2 bp (Int64.ofInt ((Int64.ofInt (op.toInt + (24 : Nat))).toInt + (0 : Nat))) (.flt .f64) =
      some (.int .u64 bits) := by
    rw [int64_ofInt_add_zero, show ((24 : Nat) : Int) = 24 from rfl, readVal_of_block_eq' (hne2 bp hbp_ne)]; exact hrn
  have hbin := applyBinary_u64_ne_zero (cfg := strict) (tags := prog.tags) (m := m2) bits
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))))
  refine wp_var_rval (by simp [List.lookup]) trivial hrdP ?_
  refine wp_arrow_lval rfl hfl1 ?_
  refine wp_member_rval hfl2 trivial hrn2 ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  refine wp_bin_rval hbin ?_
  refine wp_return_val_top rfl rfl rfl (castVal_i32_self _) (castVal_i32_self _)
    ⟨⟨by simp only [freeStack_nextBlock]; exact le_nextBlock_succ hnb, fun b hb _ => ?_⟩, ⟨_, rfl⟩, ?_⟩
  · have hne : b ≠ bid := hbid ▸ isSome_ne_next hb
    rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne]),
      freeStack_blocks_of_not_mem (by simp), hne2 b hne]
  · have hbeq : (((m2.freeStack []).freeStack [bid]).freeStack []).blocks bp = m.blocks bp := by
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbp_ne]),
        freeStack_blocks_of_not_mem (by simp), hne2 bp hbp_ne]
    refine ⟨bits, ⟨bp, op, rfl, ?_⟩, ?_⟩
    · rw [readVal_of_block_eq' hbeq]; exact hrn
    · by_cases h : (bits == 0) = true <;> (simp only [h, ↓reduceIte]; rfl)

/-! ## 6. `AMFProp_GetName` -/

theorem getName_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMFProp_GetName_contract.paramTys.length)
    (hpre : AMFProp_GetName_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMFProp_GetName" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMFProp_GetName_contract.retTy rv ∧
        AMFProp_GetName_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMFProp_GetName" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMFProp_GetName" b ∨
          AMFProp_GetName_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨prop, name, rfl⟩ : ∃ a b, args = [a, b] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | exact ⟨a, b, rfl⟩ | cases hlen
  obtain ⟨⟨bp, op, blkp, rfl, hbp, hinp, _⟩, ⟨bn, on_, blkn, rfl, hbn, hp_n, hinn, _⟩, hdisjN⟩ := hpre
  have htags := hInit.1
  have hszA : sizeofTy prog.tags avalTy = 16 := by rw [htags]; exact sizeof_avalTy
  have hszP : sizeofTy prog.tags (.structTy "AMFObjectProperty") = 48 := by rw [htags]; exact sizeof_AMFObjectProperty
  have hin16p : Mem.inBounds blkp op 16 = true := by
    rw [inBounds_iff] at hinp ⊢; rw [hszP] at hinp; omega
  have hin16n : Mem.inBounds blkn on_ 16 = true := by
    have hszA' : sizeofTy prog.tags (.structTy "AVal") = 16 := by rw [htags]; exact sizeof_AVal
    rwa [hszA'] at hinn
  obtain ⟨bs, hrdBs, hbsLen⟩ := readBytes_of_inBounds hbp hin16p
  have hco : coerceCallArgs m (amfTU_fn_AMFProp_GetName.params.map (·.ty)) false
      [(.ptr bp op, .void), (.ptr bn on_, .void)] = some [.ptr bp op, .ptr bn on_] := by
    simp [amfTU_fn_AMFProp_GetName, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  have hdisj : ∀ b, AMFProp_GetName_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bp op, .ptr bn on_] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMFProp_GetName_contract, writes, List.mem_singleton, exists_eq_left, PtrBlock, Option.some.injEq] at hm
    subst hm; exact hdisjN bn rfl
  refine amf_direct_bridge (allowed := AMFProp_GetName_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bp op, .ptr bn on_])
    hInit hdbg hlg hdisj fn_AMFProp_GetName proto_AMFProp_GetName (by cbv) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro n s _ hd
  refine wp_call_internal hd (hInit.2.2.1 ▸ fn_AMFProp_GetName) hco
    (pushCallParams_ptr2_exists (Or.inr ⟨bp, op, rfl⟩) (Or.inr ⟨bn, on_, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bid1, m2, hbid1, hnb2, hrd1, hne2, hpush1⟩ :=
    pushCallParams_ptr_step (el := amfPropTy) (Or.inr ⟨bp, op, rfl⟩) hpush
  obtain ⟨bid2, m3, hbid2, hnb3, hrd2, hne3, hpush2⟩ :=
    pushCallParams_ptr_step (el := avalTy) (Or.inr ⟨bn, on_, rfl⟩) hpush1
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m3 = m1 := by
    simpa [pushCallParams] using hpush2
  have hne12 : bid1 ≠ bid2 := by rw [hbid1, hbid2, hnb2]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hrd1' : Sem.readVal prog.tags m3 bid1 0 (.ptr amfPropTy) = some (.ptr bp op) := by
    rw [readVal_of_block_eq' (hne3 bid1 hne12)]; exact hrd1
  have hbp_ne1 : bp ≠ bid1 := hbid1 ▸ lt_next_ne hbp
  have hbp_ne2 : bp ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hbp
  have hbn_ne1 : bn ≠ bid1 := hbid1 ▸ lt_next_ne hbn
  have hbn_ne2 : bn ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hbn
  have hbn3 : m3.blocks bn = some blkn := (hne3 bn hbn_ne2).trans ((hne2 bn hbn_ne1).trans hbn)
  have hrdBs3 : m3.readBytes bp (Int64.ofInt (op.toInt + (0 : Nat))) (sizeofTy prog.tags avalTy) = some bs := by
    rw [hszA, show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero, int64_ofInt_toInt,
      readBytes_of_block_eq (hne3 bp hbp_ne2), readBytes_of_block_eq (hne2 bp hbp_ne1)]; exact hrdBs
  obtain ⟨m4, hwr4⟩ := writeBytes_eq_some hbn3 hp_n (by rw [hbsLen]; exact hin16n)
  have hnb4 : m4.nextBlock = m3.nextBlock := writeBytes_nextBlock_eq hwr4
  have hflName : fieldLayout? prog.tags amfPropTy "p_name" = some (0, avalTy) := by
    rw [htags]; exact field_AMFProp_name
  have hne_nm : ("prop" == "name") = false := by decide
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  refine wp_var_rval (by simp [List.lookup]) trivial hrd2 ?_
  refine wp_deref_lval rfl ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  refine wp_var_rval (by simp [List.lookup, hne_nm]) trivial hrd1' ?_
  refine wp_arrow_struct rfl hflName rfl hrdBs3 ?_
  refine wp_assign_struct (hbsLen.trans hszA.symm) hwr4 ?_
  refine wp_discard_void_exit ⟨⟨by simp only [freeStack_nextBlock]; rw [hnb4]; exact le_nextBlock_succ2 hnb2 hnb3, fun b hb hna => ?_⟩, rfl, ?_⟩
  · have hne_b1 : b ≠ bid1 := hbid1 ▸ isSome_ne_next hb
    have hne_b2 : b ≠ bid2 := hbid2 ▸ hnb2 ▸ isSome_ne_next_succ hb
    have hne_bn : b ≠ bn := fun heq => hna (by
      subst heq; simp [AMFProp_GetName_contract, writes, PtrBlock])
    rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne_b1, hne_b2]),
      freeStack_blocks_of_not_mem (by simp), writeBytes_blocks_ne hwr4 hne_bn, hne3 b hne_b2, hne2 b hne_b1]
  · have hrd4 : m4.readBytes bn on_ 16 = some bs := by
      have := readBytes_writeBytes_same hbn3 hwr4; rwa [hbsLen] at this
    have hbeq : (((m4.freeStack []).freeStack [bid2, bid1]).freeStack []).blocks bn = m4.blocks bn := by
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbn_ne1, hbn_ne2]),
        freeStack_blocks_of_not_mem (by simp)]
    refine ⟨bp, op, bn, on_, bs, rfl, rfl, hrdBs, ?_⟩
    rw [readBytes_of_block_eq hbeq]; exact hrd4

/-! ## 7. `AMFProp_SetName` -/

theorem setName_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMFProp_SetName_contract.paramTys.length)
    (hpre : AMFProp_SetName_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMFProp_SetName" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMFProp_SetName_contract.retTy rv ∧
        AMFProp_SetName_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMFProp_SetName" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMFProp_SetName" b ∨
          AMFProp_SetName_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨prop, name, rfl⟩ : ∃ a b, args = [a, b] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | exact ⟨a, b, rfl⟩ | cases hlen
  obtain ⟨⟨bp, op, blkp, rfl, hbp, hp_p, hinp, _⟩, hdisjP, ⟨bn, on_, blkn, rfl, hbn, hinn, _⟩⟩ := hpre
  have htags := hInit.1
  have hszA : sizeofTy prog.tags avalTy = 16 := by rw [htags]; exact sizeof_avalTy
  have hszP : sizeofTy prog.tags (.structTy "AMFObjectProperty") = 48 := by rw [htags]; exact sizeof_AMFObjectProperty
  have hin16p : Mem.inBounds blkp op 16 = true := by
    rw [inBounds_iff] at hinp ⊢; rw [hszP] at hinp; omega
  have hin16n : Mem.inBounds blkn on_ 16 = true := by
    have hszA' : sizeofTy prog.tags (.structTy "AVal") = 16 := by rw [htags]; exact sizeof_AVal
    rwa [hszA'] at hinn
  obtain ⟨bs, hrdBs, hbsLen⟩ := readBytes_of_inBounds hbn hin16n
  have hco : coerceCallArgs m (amfTU_fn_AMFProp_SetName.params.map (·.ty)) false
      [(.ptr bp op, .void), (.ptr bn on_, .void)] = some [.ptr bp op, .ptr bn on_] := by
    simp [amfTU_fn_AMFProp_SetName, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  have hdisj : ∀ b, AMFProp_SetName_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bp op, .ptr bn on_] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMFProp_SetName_contract, writes, List.mem_singleton, exists_eq_left, PtrBlock, Option.some.injEq] at hm
    subst hm; exact hdisjP bp rfl
  refine amf_direct_bridge (allowed := AMFProp_SetName_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bp op, .ptr bn on_])
    hInit hdbg hlg hdisj fn_AMFProp_SetName proto_AMFProp_SetName (by cbv) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro n s _ hd
  refine wp_call_internal hd (hInit.2.2.1 ▸ fn_AMFProp_SetName) hco
    (pushCallParams_ptr2_exists (Or.inr ⟨bp, op, rfl⟩) (Or.inr ⟨bn, on_, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bid1, m2, hbid1, hnb2, hrd1, hne2, hpush1⟩ :=
    pushCallParams_ptr_step (el := amfPropTy) (Or.inr ⟨bp, op, rfl⟩) hpush
  obtain ⟨bid2, m3, hbid2, hnb3, hrd2, hne3, hpush2⟩ :=
    pushCallParams_ptr_step (el := avalTy) (Or.inr ⟨bn, on_, rfl⟩) hpush1
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m3 = m1 := by
    simpa [pushCallParams] using hpush2
  have hne12 : bid1 ≠ bid2 := by rw [hbid1, hbid2, hnb2]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hrd1' : Sem.readVal prog.tags m3 bid1 0 (.ptr amfPropTy) = some (.ptr bp op) := by
    rw [readVal_of_block_eq' (hne3 bid1 hne12)]; exact hrd1
  have hbp_ne1 : bp ≠ bid1 := hbid1 ▸ lt_next_ne hbp
  have hbp_ne2 : bp ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hbp
  have hbn_ne1 : bn ≠ bid1 := hbid1 ▸ lt_next_ne hbn
  have hbn_ne2 : bn ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hbn
  have hbp3 : m3.blocks bp = some blkp := (hne3 bp hbp_ne2).trans ((hne2 bp hbp_ne1).trans hbp)
  have hrdBs3 : m3.readBytes bn on_ (sizeofTy prog.tags avalTy) = some bs := by
    rw [hszA, readBytes_of_block_eq (hne3 bn hbn_ne2), readBytes_of_block_eq (hne2 bn hbn_ne1)]; exact hrdBs
  obtain ⟨m4, hwr4⟩ := writeBytes_eq_some hbp3 hp_p (by rw [hbsLen]; exact hin16p)
  have hwr4' : m3.writeBytes bp (Int64.ofInt (op.toInt + (0 : Nat))) bs = some m4 := by
    rwa [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero, int64_ofInt_toInt]
  have hnb4 : m4.nextBlock = m3.nextBlock := writeBytes_nextBlock_eq hwr4
  have hflName : fieldLayout? prog.tags amfPropTy "p_name" = some (0, avalTy) := by
    rw [htags]; exact field_AMFProp_name
  have hne_nm : ("prop" == "name") = false := by decide
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  refine wp_var_rval (by simp [List.lookup, hne_nm]) trivial hrd1' ?_
  refine wp_arrow_lval rfl hflName ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  refine wp_var_rval (by simp [List.lookup]) trivial hrd2 ?_
  refine wp_deref_struct rfl rfl hrdBs3 ?_
  refine wp_assign_struct (hbsLen.trans hszA.symm) hwr4' ?_
  refine wp_discard_void_exit ⟨⟨by simp only [freeStack_nextBlock]; rw [hnb4]; exact le_nextBlock_succ2 hnb2 hnb3, fun b hb hna => ?_⟩, rfl, ?_⟩
  · have hne_b1 : b ≠ bid1 := hbid1 ▸ isSome_ne_next hb
    have hne_b2 : b ≠ bid2 := hbid2 ▸ hnb2 ▸ isSome_ne_next_succ hb
    have hne_bp : b ≠ bp := fun heq => hna (by
      subst heq; simp [AMFProp_SetName_contract, writes, PtrBlock])
    rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne_b1, hne_b2]),
      freeStack_blocks_of_not_mem (by simp), writeBytes_blocks_ne hwr4 hne_bp, hne3 b hne_b2, hne2 b hne_b1]
  · have hrd4 : m4.readBytes bp op 16 = some bs := by
      have := readBytes_writeBytes_same hbp3 hwr4; rwa [hbsLen] at this
    have hbeq : (((m4.freeStack []).freeStack [bid2, bid1]).freeStack []).blocks bp = m4.blocks bp := by
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbp_ne1, hbp_ne2]),
        freeStack_blocks_of_not_mem (by simp)]
    refine ⟨bp, op, bn, on_, bs, rfl, rfl, hrdBs, ?_⟩
    rw [readBytes_of_block_eq hbeq]; exact hrd4

/-! ## 8. `AMFProp_GetString` -/

theorem getString_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMFProp_GetString_contract.paramTys.length)
    (hpre : AMFProp_GetString_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMFProp_GetString" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMFProp_GetString_contract.retTy rv ∧
        AMFProp_GetString_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMFProp_GetString" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMFProp_GetString" b ∨
          AMFProp_GetString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨prop, str, rfl⟩ : ∃ a b, args = [a, b] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | exact ⟨a, b, rfl⟩ | cases hlen
  obtain ⟨⟨⟨bp, op, blkp, rfl, hbp, hinp, _⟩, (t : BitVec 32), hrt⟩, ⟨bs_, os_, blks, rfl, hbs, hp_s, hins, _⟩, hdisjS⟩ := hpre
  have htags := hInit.1
  have hgenv := hInit.2.1
  have hstat := hInit.2.2.2.2.1
  have herrno := hInit.2.2.2.2.2.1
  have hno := hInit.2.2.2.2.2.2.1
  obtain ⟨b_av, blk_av, hav_ne0, hav_lu, hav_m0, hav_k, hav_ro, hav_sz, _, hav_rb0⟩ := hInit.2.2.2.2.2.2.2.2.2
  have hav_m : m.blocks b_av = some blk_av :=
    (hlg.1 b_av blk_av hav_m0 (herrno ▸ hav_ne0) hav_k).1 hav_ro
  have hav_rb : m.readBytes b_av 0 16 = some (Mem.encodeNull ++ Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0)) := by
    rw [readBytes_of_block_eq (hav_m.trans hav_m0.symm)]; exact hav_rb0
  have hszA : sizeofTy prog.tags avalTy = 16 := by rw [htags]; exact sizeof_avalTy
  have hszA_const : sizeofTy prog.tags (.const_ avalTy) = 16 := by rw [htags]; exact sizeof_const_avalTy
  have hszP : sizeofTy prog.tags (.structTy "AMFObjectProperty") = 48 := by rw [htags]; exact sizeof_AMFObjectProperty
  have hin16s : Mem.inBounds blks os_ 16 = true := by
    have hszA' : sizeofTy prog.tags (.structTy "AVal") = 16 := by rw [htags]; exact sizeof_AVal
    rwa [hszA'] at hins
  have h24_toInt : (Int64.ofInt (op.toInt + 24)).toInt = op.toInt + 24 := by
    have ⟨hlo, hhi⟩ := inBounds_iff.mp hinp
    rw [hszP] at hhi
    have hlt := blkp.sizeLt
    have : op.toInt + 24 = ((op.toInt.toNat + 24 : Nat) : Int) := by omega
    rw [this, int64_ofNat_toInt (by omega)]
  have hin24p : Mem.inBounds blkp (Int64.ofInt (op.toInt + 24)) 16 = true := by
    rw [inBounds_iff] at hinp ⊢; rw [hszP] at hinp; rw [h24_toInt]; omega
  obtain ⟨bsVal, hrdVal, hlenVal⟩ := readBytes_of_inBounds hbp hin24p
  have hco : coerceCallArgs m (amfTU_fn_AMFProp_GetString.params.map (·.ty)) false
      [(.ptr bp op, .void), (.ptr bs_ os_, .void)] = some [.ptr bp op, .ptr bs_ os_] := by
    simp [amfTU_fn_AMFProp_GetString, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  have hdisj : ∀ b, AMFProp_GetString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bp op, .ptr bs_ os_] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMFProp_GetString_contract, writes, List.mem_singleton, exists_eq_left, PtrBlock, Option.some.injEq] at hm
    subst hm; exact hdisjS bs_ rfl
  refine amf_direct_bridge (allowed := AMFProp_GetString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bp op, .ptr bs_ os_])
    hInit hdbg hlg hdisj fn_AMFProp_GetString proto_AMFProp_GetString (by cbv) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro n s _ hd
  refine wp_call_internal hd (hInit.2.2.1 ▸ fn_AMFProp_GetString) hco
    (pushCallParams_ptr2_exists (Or.inr ⟨bp, op, rfl⟩) (Or.inr ⟨bs_, os_, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bid1, m2, hbid1, hnb2, hrd1, hne2, hpush1⟩ :=
    pushCallParams_ptr_step (el := amfPropTy) (Or.inr ⟨bp, op, rfl⟩) hpush
  obtain ⟨bid2, m3, hbid2, hnb3, hrd2, hne3, hpush2⟩ :=
    pushCallParams_ptr_step (el := avalTy) (Or.inr ⟨bs_, os_, rfl⟩) hpush1
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m3 = m1 := by
    simpa [pushCallParams] using hpush2
  have hne12 : bid1 ≠ bid2 := by rw [hbid1, hbid2, hnb2]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hrd1' : Sem.readVal prog.tags m3 bid1 0 (.ptr amfPropTy) = some (.ptr bp op) := by
    rw [readVal_of_block_eq' (hne3 bid1 hne12)]; exact hrd1
  have hbp_ne1 : bp ≠ bid1 := hbid1 ▸ lt_next_ne hbp
  have hbp_ne2 : bp ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hbp
  have hbs_ne1 : bs_ ≠ bid1 := hbid1 ▸ lt_next_ne hbs
  have hbs_ne2 : bs_ ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hbs
  have hav_ne1 : b_av ≠ bid1 := hbid1 ▸ lt_next_ne hav_m
  have hav_ne2 : b_av ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hav_m
  have hbs3 : m3.blocks bs_ = some blks := (hne3 bs_ hbs_ne2).trans ((hne2 bs_ hbs_ne1).trans hbs)
  have hrt3 : Sem.readVal prog.tags m3 bp (Int64.ofInt (op.toInt + 16)) amfDataTypeTy = some (.int .u32 t) := by
    rw [readVal_of_block_eq' (hne3 bp hbp_ne2), readVal_of_block_eq' (hne2 bp hbp_ne1)]
    simpa [readField?, htags, field_AMFProp_type] using hrt
  have hflType : fieldLayout? prog.tags amfPropTy "p_type" = some (16, amfDataTypeTy) := by
    rw [htags]; exact field_AMFProp_type
  have hne_ps : ("prop" == "str") = false := by decide
  have hlu_strEnum : (("str", bid2, .ptr avalTy) :: ("prop", bid1, .ptr amfPropTy) ::
      (prog.fnStatics "AMFProp_GetString" ++ prog.globalEnv)).lookup "AMF_STRING" = none := by
    rw [hstat, List.nil_append, hgenv]
    have h1 : ("AMF_STRING" == "str") = false := by decide
    have h2 : ("AMF_STRING" == "prop") = false := by decide
    simp only [List.lookup, h1, h2]
    exact hno "AMF_STRING" (by decide)
  have henumS : enumConst? prog.tags "AMF_STRING" = some 2 := by rw [htags]; exact enumConst_AMF_STRING
  have hbin := applyBinary_u32_eq_const (cfg := strict) (tags := prog.tags) (m := m3) (ty := amfDataTypeTy.decay)
    rfl t 2 (by decide)
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  refine wp_var_rval (by simp [List.lookup, hne_ps]) trivial hrd1' ?_
  refine wp_arrow_rval rfl hflType trivial hrt3 ?_
  refine WP.of_exprPure rfl ?_
  refine wp_var_enum hlu_strEnum henumS ?_
  refine wp_bin_rval hbin ?_
  by_cases hteq : t = 2#32
  · have htb : (t == 2#32) = true := beq_iff_eq.mpr hteq
    have hflVu : fieldLayout? prog.tags amfPropTy "p_vu" = some (24, pvuUnionTy) := by
      rw [htags]; exact field_AMFProp_vu
    have hflAv : fieldLayout? prog.tags pvuUnionTy "p_aval" = some (0, avalTy) := by
      rw [htags]; exact field_pvu_aval
    have hrdVal3 : m3.readBytes bp (Int64.ofInt ((Int64.ofInt (op.toInt + (24 : Nat))).toInt + (0 : Nat)))
        (sizeofTy prog.tags avalTy) = some bsVal := by
      rw [int64_ofInt_add_zero, show ((24 : Nat) : Int) = 24 from rfl, hszA,
        readBytes_of_block_eq (hne3 bp hbp_ne2), readBytes_of_block_eq (hne2 bp hbp_ne1)]; exact hrdVal
    obtain ⟨m4, hwr4⟩ := writeBytes_eq_some hbs3 hp_s (by rw [hlenVal]; exact hin16s)
    have hnb4 : m4.nextBlock = m3.nextBlock := writeBytes_nextBlock_eq hwr4
    refine wp_branch (b := true) (by simp only [htb, ↓reduceIte]; exact isTruthy_i32_one) ?_
    refine WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
    refine wp_var_rval (by simp [List.lookup]) trivial hrd2 ?_
    refine wp_deref_lval rfl ?_
    refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
    refine wp_var_rval (by simp [List.lookup, hne_ps]) trivial hrd1' ?_
    refine wp_arrow_lval rfl hflVu ?_
    refine wp_member_struct hflAv rfl hrdVal3 ?_
    refine wp_assign_struct (hlenVal.trans hszA.symm) hwr4 ?_
    refine wp_discard_void_exit ⟨⟨by simp only [freeStack_nextBlock]; rw [hnb4]; exact le_nextBlock_succ2 hnb2 hnb3, fun b hb hna => ?_⟩, rfl, ?_⟩
    · have hne_b1 : b ≠ bid1 := hbid1 ▸ isSome_ne_next hb
      have hne_b2 : b ≠ bid2 := hbid2 ▸ hnb2 ▸ isSome_ne_next_succ hb
      have hne_bs : b ≠ bs_ := fun heq => hna (by
        subst heq; simp [AMFProp_GetString_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne_b1, hne_b2]),
        freeStack_blocks_of_not_mem (by simp), writeBytes_blocks_ne hwr4 hne_bs, hne3 b hne_b2, hne2 b hne_b1]
    · have hrd4 : m4.readBytes bs_ os_ 16 = some bsVal := by
        have := readBytes_writeBytes_same hbs3 hwr4; rwa [hlenVal] at this
      have hbeq : (((m4.freeStack []).freeStack [bid2, bid1]).freeStack []).blocks bs_ = m4.blocks bs_ := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbs_ne1, hbs_ne2]),
          freeStack_blocks_of_not_mem (by simp)]
      refine ⟨bp, op, bs_, os_, t, bsVal, rfl, rfl, hrt, ?_, ?_⟩
      · split
        · exact hrdVal
        · next h => exact False.elim (h (beq_iff_eq.mpr hteq))
      · rw [readBytes_of_block_eq hbeq]; exact hrd4
  · have htb : (t == 2#32) = false := beq_false_of_ne hteq
    let emptyBytes := Mem.encodeNull ++ Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0)
    have hlenE : emptyBytes.length = 16 := by decide
    have hlu_av : (("str", bid2, .ptr avalTy) :: ("prop", bid1, .ptr amfPropTy) ::
        (prog.fnStatics "AMFProp_GetString" ++ prog.globalEnv)).lookup "AV_empty" =
        some (b_av, .const_ avalTy) := by
      rw [hstat, List.nil_append, hgenv]
      have h1 : ("AV_empty" == "str") = false := by decide
      have h2 : ("AV_empty" == "prop") = false := by decide
      simp only [List.lookup, h1, h2, hav_lu]
    have hav_rb3 : m3.readBytes b_av 0 (sizeofTy prog.tags (.const_ avalTy)) = some emptyBytes := by
      rw [hszA_const, readBytes_of_block_eq (hne3 b_av hav_ne2), readBytes_of_block_eq (hne2 b_av hav_ne1)]; exact hav_rb
    obtain ⟨m4, hwr4⟩ := writeBytes_eq_some hbs3 hp_s (by rw [hlenE]; exact hin16s)
    have hnb4 : m4.nextBlock = m3.nextBlock := writeBytes_nextBlock_eq hwr4
    refine wp_branch (b := false) (by simp only [htb, Bool.false_eq_true, ↓reduceIte]; exact isTruthy_i32_zero) ?_
    refine WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
    refine wp_var_rval (by simp [List.lookup]) trivial hrd2 ?_
    refine wp_deref_lval rfl ?_
    refine WP.of_exprPure rfl ?_
    refine wp_var_struct hlu_av rfl hav_rb3 ?_
    refine wp_assign_struct (hlenE.trans hszA.symm) hwr4 ?_
    refine wp_discard_void_exit ⟨⟨by simp only [freeStack_nextBlock]; rw [hnb4]; exact le_nextBlock_succ2 hnb2 hnb3, fun b hb hna => ?_⟩, rfl, ?_⟩
    · have hne_b1 : b ≠ bid1 := hbid1 ▸ isSome_ne_next hb
      have hne_b2 : b ≠ bid2 := hbid2 ▸ hnb2 ▸ isSome_ne_next_succ hb
      have hne_bs : b ≠ bs_ := fun heq => hna (by
        subst heq; simp [AMFProp_GetString_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne_b1, hne_b2]),
        freeStack_blocks_of_not_mem (by simp), writeBytes_blocks_ne hwr4 hne_bs, hne3 b hne_b2, hne2 b hne_b1]
    · have hrd4 : m4.readBytes bs_ os_ 16 = some emptyBytes := by
        have := readBytes_writeBytes_same hbs3 hwr4; rwa [hlenE] at this
      have hbeq : (((m4.freeStack []).freeStack [bid2, bid1]).freeStack []).blocks bs_ = m4.blocks bs_ := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbs_ne1, hbs_ne2]),
          freeStack_blocks_of_not_mem (by simp)]
      refine ⟨bp, op, bs_, os_, t, emptyBytes, rfl, rfl, hrt, ?_, ?_⟩
      · split
        · next h => change (t == 2#32) = true at h; rw [htb] at h; cases h
        · rfl
      · rw [readBytes_of_block_eq hbeq]; exact hrd4

/-! ## 9. `AMFProp_GetObject` -/

theorem getObject_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMFProp_GetObject_contract.paramTys.length)
    (hpre : AMFProp_GetObject_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMFProp_GetObject" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMFProp_GetObject_contract.retTy rv ∧
        AMFProp_GetObject_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMFProp_GetObject" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMFProp_GetObject" b ∨
          AMFProp_GetObject_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨prop, obj, rfl⟩ : ∃ a b, args = [a, b] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | exact ⟨a, b, rfl⟩ | cases hlen
  obtain ⟨⟨⟨bp, op, blkp, rfl, hbp, hinp, _⟩, (t : BitVec 32), hrt⟩, ⟨bo, oo, blko, rfl, hbo, hp_o, hino, _⟩, hdisjO⟩ := hpre
  have htags := hInit.1
  have hgenv := hInit.2.1
  have hstat := hInit.2.2.2.2.1
  have herrno := hInit.2.2.2.2.2.1
  have hno := hInit.2.2.2.2.2.2.1
  obtain ⟨b_oi, blk_oi, hoi_ne0, hoi_lu, hoi_m0, hoi_k, hoi_ro, hoi_sz, _, hoi_rb0⟩ := hInit.2.2.2.2.2.2.2.2.1
  have hoi_m : m.blocks b_oi = some blk_oi :=
    (hlg.1 b_oi blk_oi hoi_m0 (herrno ▸ hoi_ne0) hoi_k).1 hoi_ro
  have hoi_rb : m.readBytes b_oi 0 16 = some (Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0) ++ Mem.encodeNull) := by
    rw [readBytes_of_block_eq (hoi_m.trans hoi_m0.symm)]; exact hoi_rb0
  have hszO : sizeofTy prog.tags amfObjTy = 16 := by rw [htags]; exact sizeof_amfObjTy
  have hszO_const : sizeofTy prog.tags (.const_ amfObjTy) = 16 := by rw [htags]; exact sizeof_const_amfObjTy
  have hszP : sizeofTy prog.tags (.structTy "AMFObjectProperty") = 48 := by rw [htags]; exact sizeof_AMFObjectProperty
  have hin16o : Mem.inBounds blko oo 16 = true := by
    have hszO' : sizeofTy prog.tags (.structTy "AMFObject") = 16 := by rw [htags]; exact sizeof_AMFObject
    rwa [hszO'] at hino
  have h24_toInt : (Int64.ofInt (op.toInt + 24)).toInt = op.toInt + 24 := by
    have ⟨hlo, hhi⟩ := inBounds_iff.mp hinp
    rw [hszP] at hhi
    have hlt := blkp.sizeLt
    have : op.toInt + 24 = ((op.toInt.toNat + 24 : Nat) : Int) := by omega
    rw [this, int64_ofNat_toInt (by omega)]
  have hin24p : Mem.inBounds blkp (Int64.ofInt (op.toInt + 24)) 16 = true := by
    rw [inBounds_iff] at hinp ⊢; rw [hszP] at hinp; rw [h24_toInt]; omega
  obtain ⟨bsVal, hrdVal, hlenVal⟩ := readBytes_of_inBounds hbp hin24p
  have hco : coerceCallArgs m (amfTU_fn_AMFProp_GetObject.params.map (·.ty)) false
      [(.ptr bp op, .void), (.ptr bo oo, .void)] = some [.ptr bp op, .ptr bo oo] := by
    simp [amfTU_fn_AMFProp_GetObject, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  have hdisj : ∀ b, AMFProp_GetObject_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bp op, .ptr bo oo] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMFProp_GetObject_contract, writes, List.mem_singleton, exists_eq_left, PtrBlock, Option.some.injEq] at hm
    subst hm; exact hdisjO bo rfl
  refine amf_direct_bridge (allowed := AMFProp_GetObject_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bp op, .ptr bo oo])
    hInit hdbg hlg hdisj fn_AMFProp_GetObject proto_AMFProp_GetObject (by cbv) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro n s _ hd
  refine wp_call_internal hd (hInit.2.2.1 ▸ fn_AMFProp_GetObject) hco
    (pushCallParams_ptr2_exists (Or.inr ⟨bp, op, rfl⟩) (Or.inr ⟨bo, oo, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bid1, m2, hbid1, hnb2, hrd1, hne2, hpush1⟩ :=
    pushCallParams_ptr_step (el := amfPropTy) (Or.inr ⟨bp, op, rfl⟩) hpush
  obtain ⟨bid2, m3, hbid2, hnb3, hrd2, hne3, hpush2⟩ :=
    pushCallParams_ptr_step (el := amfObjTy) (Or.inr ⟨bo, oo, rfl⟩) hpush1
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m3 = m1 := by
    simpa [pushCallParams] using hpush2
  have hne12 : bid1 ≠ bid2 := by rw [hbid1, hbid2, hnb2]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hrd1' : Sem.readVal prog.tags m3 bid1 0 (.ptr amfPropTy) = some (.ptr bp op) := by
    rw [readVal_of_block_eq' (hne3 bid1 hne12)]; exact hrd1
  have hbp_ne1 : bp ≠ bid1 := hbid1 ▸ lt_next_ne hbp
  have hbp_ne2 : bp ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hbp
  have hbo_ne1 : bo ≠ bid1 := hbid1 ▸ lt_next_ne hbo
  have hbo_ne2 : bo ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hbo
  have hoi_ne1 : b_oi ≠ bid1 := hbid1 ▸ lt_next_ne hoi_m
  have hoi_ne2 : b_oi ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hoi_m
  have hbo3 : m3.blocks bo = some blko := (hne3 bo hbo_ne2).trans ((hne2 bo hbo_ne1).trans hbo)
  have hrt3 : Sem.readVal prog.tags m3 bp (Int64.ofInt (op.toInt + 16)) amfDataTypeTy = some (.int .u32 t) := by
    rw [readVal_of_block_eq' (hne3 bp hbp_ne2), readVal_of_block_eq' (hne2 bp hbp_ne1)]
    simpa [readField?, htags, field_AMFProp_type] using hrt
  have hflType : fieldLayout? prog.tags amfPropTy "p_type" = some (16, amfDataTypeTy) := by
    rw [htags]; exact field_AMFProp_type
  have hne_po : ("prop" == "obj") = false := by decide
  have hlu_objEnum : (("obj", bid2, .ptr amfObjTy) :: ("prop", bid1, .ptr amfPropTy) ::
      (prog.fnStatics "AMFProp_GetObject" ++ prog.globalEnv)).lookup "AMF_OBJECT" = none := by
    rw [hstat, List.nil_append, hgenv]
    have h1 : ("AMF_OBJECT" == "obj") = false := by decide
    have h2 : ("AMF_OBJECT" == "prop") = false := by decide
    simp only [List.lookup, h1, h2]
    exact hno "AMF_OBJECT" (by decide)
  have henumO : enumConst? prog.tags "AMF_OBJECT" = some 3 := by rw [htags]; exact enumConst_AMF_OBJECT
  have hbin := applyBinary_u32_eq_const (cfg := strict) (tags := prog.tags) (m := m3) (ty := amfDataTypeTy.decay)
    rfl t 3 (by decide)
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  refine wp_var_rval (by simp [List.lookup, hne_po]) trivial hrd1' ?_
  refine wp_arrow_rval rfl hflType trivial hrt3 ?_
  refine WP.of_exprPure rfl ?_
  refine wp_var_enum hlu_objEnum henumO ?_
  refine wp_bin_rval hbin ?_
  by_cases hteq : t = 3#32
  · have htb : (t == 3#32) = true := beq_iff_eq.mpr hteq
    have hflVu : fieldLayout? prog.tags amfPropTy "p_vu" = some (24, pvuUnionTy) := by
      rw [htags]; exact field_AMFProp_vu
    have hflObj : fieldLayout? prog.tags pvuUnionTy "p_object" = some (0, amfObjTy) := by
      rw [htags]; exact field_pvu_object
    have hrdVal3 : m3.readBytes bp (Int64.ofInt ((Int64.ofInt (op.toInt + (24 : Nat))).toInt + (0 : Nat)))
        (sizeofTy prog.tags amfObjTy) = some bsVal := by
      rw [int64_ofInt_add_zero, show ((24 : Nat) : Int) = 24 from rfl, hszO,
        readBytes_of_block_eq (hne3 bp hbp_ne2), readBytes_of_block_eq (hne2 bp hbp_ne1)]; exact hrdVal
    obtain ⟨m4, hwr4⟩ := writeBytes_eq_some hbo3 hp_o (by rw [hlenVal]; exact hin16o)
    have hnb4 : m4.nextBlock = m3.nextBlock := writeBytes_nextBlock_eq hwr4
    refine wp_branch (b := true) (by simp only [htb, ↓reduceIte]; exact isTruthy_i32_one) ?_
    refine WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
    refine wp_var_rval (by simp [List.lookup]) trivial hrd2 ?_
    refine wp_deref_lval rfl ?_
    refine WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
    refine wp_var_rval (by simp [List.lookup, hne_po]) trivial hrd1' ?_
    refine wp_arrow_lval rfl hflVu ?_
    refine wp_member_struct hflObj rfl hrdVal3 ?_
    refine wp_assign_struct (hlenVal.trans hszO.symm) hwr4 ?_
    refine wp_discard_void_exit ⟨⟨by simp only [freeStack_nextBlock]; rw [hnb4]; exact le_nextBlock_succ2 hnb2 hnb3, fun b hb hna => ?_⟩, rfl, ?_⟩
    · have hne_b1 : b ≠ bid1 := hbid1 ▸ isSome_ne_next hb
      have hne_b2 : b ≠ bid2 := hbid2 ▸ hnb2 ▸ isSome_ne_next_succ hb
      have hne_bo : b ≠ bo := fun heq => hna (by
        subst heq; simp [AMFProp_GetObject_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne_b1, hne_b2]),
        freeStack_blocks_of_not_mem (by simp), writeBytes_blocks_ne hwr4 hne_bo, hne3 b hne_b2, hne2 b hne_b1]
    · have hrd4 : m4.readBytes bo oo 16 = some bsVal := by
        have := readBytes_writeBytes_same hbo3 hwr4; rwa [hlenVal] at this
      have hbeq : (((m4.freeStack []).freeStack [bid2, bid1]).freeStack []).blocks bo = m4.blocks bo := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbo_ne1, hbo_ne2]),
          freeStack_blocks_of_not_mem (by simp)]
      refine ⟨bp, op, bo, oo, t, bsVal, rfl, rfl, hrt, ?_, ?_⟩
      · split
        · exact hrdVal
        · next h => exact False.elim (h (beq_iff_eq.mpr hteq))
      · rw [readBytes_of_block_eq hbeq]; exact hrd4
  · have htb : (t == 3#32) = false := beq_false_of_ne hteq
    let invBytes := Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0) ++ Mem.encodeNull
    have hlenI : invBytes.length = 16 := by decide
    have hlu_oi : (("obj", bid2, .ptr amfObjTy) :: ("prop", bid1, .ptr amfPropTy) ::
        (prog.fnStatics "AMFProp_GetObject" ++ prog.globalEnv)).lookup "AMFObj_Invalid" =
        some (b_oi, .const_ amfObjTy) := by
      rw [hstat, List.nil_append, hgenv]
      have h1 : ("AMFObj_Invalid" == "obj") = false := by decide
      have h2 : ("AMFObj_Invalid" == "prop") = false := by decide
      simp only [List.lookup, h1, h2, hoi_lu]
    have hoi_rb3 : m3.readBytes b_oi 0 (sizeofTy prog.tags (.const_ amfObjTy)) = some invBytes := by
      rw [hszO_const, readBytes_of_block_eq (hne3 b_oi hoi_ne2), readBytes_of_block_eq (hne2 b_oi hoi_ne1)]; exact hoi_rb
    obtain ⟨m4, hwr4⟩ := writeBytes_eq_some hbo3 hp_o (by rw [hlenI]; exact hin16o)
    have hnb4 : m4.nextBlock = m3.nextBlock := writeBytes_nextBlock_eq hwr4
    refine wp_branch (b := false) (by simp only [htb, Bool.false_eq_true, ↓reduceIte]; exact isTruthy_i32_zero) ?_
    refine WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
    refine wp_var_rval (by simp [List.lookup]) trivial hrd2 ?_
    refine wp_deref_lval rfl ?_
    refine WP.of_exprPure rfl ?_
    refine wp_var_struct hlu_oi rfl hoi_rb3 ?_
    refine wp_assign_struct (hlenI.trans hszO.symm) hwr4 ?_
    refine wp_discard_void_exit ⟨⟨by simp only [freeStack_nextBlock]; rw [hnb4]; exact le_nextBlock_succ2 hnb2 hnb3, fun b hb hna => ?_⟩, rfl, ?_⟩
    · have hne_b1 : b ≠ bid1 := hbid1 ▸ isSome_ne_next hb
      have hne_b2 : b ≠ bid2 := hbid2 ▸ hnb2 ▸ isSome_ne_next_succ hb
      have hne_bo : b ≠ bo := fun heq => hna (by
        subst heq; simp [AMFProp_GetObject_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne_b1, hne_b2]),
        freeStack_blocks_of_not_mem (by simp), writeBytes_blocks_ne hwr4 hne_bo, hne3 b hne_b2, hne2 b hne_b1]
    · have hrd4 : m4.readBytes bo oo 16 = some invBytes := by
        have := readBytes_writeBytes_same hbo3 hwr4; rwa [hlenI] at this
      have hbeq : (((m4.freeStack []).freeStack [bid2, bid1]).freeStack []).blocks bo = m4.blocks bo := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbo_ne1, hbo_ne2]),
          freeStack_blocks_of_not_mem (by simp)]
      refine ⟨bp, op, bo, oo, t, invBytes, rfl, rfl, hrt, ?_, ?_⟩
      · split
        · next h => change (t == 3#32) = true at h; rw [htb] at h; cases h
        · rfl
      · rw [readBytes_of_block_eq hbeq]; exact hrd4

/-! ## 10. `AMF_CountProp` -/

theorem countProp_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_CountProp_contract.paramTys.length)
    (hpre : AMF_CountProp_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_CountProp" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_CountProp_contract.retTy rv ∧
        AMF_CountProp_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_CountProp" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_CountProp" b ∨
          AMF_CountProp_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨obj, rfl⟩ : ∃ a, args = [a] := by
    rcases args with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases hlen
  obtain ⟨⟨bo, oo, blko, rfl, hbo, _, _⟩, cnt, hrc⟩ := hpre
  have htags := hInit.1
  have hco : coerceCallArgs m (amfTU_fn_AMF_CountProp.params.map (·.ty)) false
      [(.ptr bo oo, .void)] = some [.ptr bo oo] := by
    simp [amfTU_fn_AMF_CountProp, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine amf_direct_bridge hInit hdbg hlg (fun _ h => False.elim h)
    fn_AMF_CountProp proto_AMF_CountProp (by cbv) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro n s _ hd
  refine wp_call_internal hd (hInit.2.2.1 ▸ fn_AMF_CountProp) hco
    (pushCallParams_ptr_exists (Or.inr ⟨bo, oo, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bid, m2, hbid, hnb, hrdO, hne2, hpush'⟩ :=
    pushCallParams_ptr_step (el := amfObjTy) (Or.inr ⟨bo, oo, rfl⟩) hpush
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m2 = m1 := by
    simpa [pushCallParams] using hpush'
  have hbo_ne : bo ≠ bid := hbid ▸ lt_next_ne hbo
  have hrc2 : Sem.readVal prog.tags m2 bo (Int64.ofInt (oo.toInt + (0 : Nat))) (.int .i32) = some (.int .i32 cnt) := by
    rw [readVal_of_block_eq' (hne2 bo hbo_ne)]
    simpa [readField?, htags, field_AMFObject_num] using hrc
  have hfl : fieldLayout? prog.tags amfObjTy "o_num" = some (0, .int .i32) := by
    rw [htags]; exact field_AMFObject_num
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl ?_))
  refine wp_var_rval (by simp [List.lookup]) trivial hrdO ?_
  refine wp_arrow_rval rfl hfl trivial hrc2 ?_
  refine wp_return_val_top rfl rfl rfl (castVal_i32_self cnt) (castVal_i32_self cnt)
    ⟨⟨by simp only [freeStack_nextBlock]; exact le_nextBlock_succ hnb, fun b hb _ => ?_⟩, ⟨cnt, rfl⟩, ?_⟩
  · have hne : b ≠ bid := hbid ▸ isSome_ne_next hb
    rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne]),
      freeStack_blocks_of_not_mem (by simp), hne2 b hne]
  · have hbeq : (((m2.freeStack []).freeStack [bid]).freeStack []).blocks bo = m.blocks bo := by
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbo_ne]),
        freeStack_blocks_of_not_mem (by simp), hne2 bo hbo_ne]
    simp only [AMF_CountProp_contract, AmfCountPropPost]
    rw [readField_of_block_eq hbeq]; exact hrc

/-! ## 11. `AMF3CD_GetProp` -/

theorem amf3cdGetProp_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF3CD_GetProp_contract.paramTys.length)
    (hpre : AMF3CD_GetProp_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF3CD_GetProp" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF3CD_GetProp_contract.retTy rv ∧
        AMF3CD_GetProp_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF3CD_GetProp" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF3CD_GetProp" b ∨
          AMF3CD_GetProp_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨cd, idxV, rfl⟩ : ∃ a b, args = [a, b] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | exact ⟨a, b, rfl⟩ | cases hlen
  obtain ⟨idx, rfl⟩ : ∃ idx : BitVec 32, idxV = .int .i32 idx := by
    rcases idxV with _ | _ | ⟨k, idx⟩ | _ | _ | _ | _ <;>
      first | (cases k <;> first | exact ⟨idx, rfl⟩ | simp [AMF3CD_GetProp_contract] at hpre) | simp [AMF3CD_GetProp_contract] at hpre
  obtain ⟨⟨bcd, ocd, blkcd, rfl, hbcd, _, _⟩, (num : BitVec 32), hrnum, hprops⟩ := hpre
  have htags := hInit.1
  have hgenv := hInit.2.1
  have hstat := hInit.2.2.2.2.1
  have herrno := hInit.2.2.2.2.2.1
  obtain ⟨b_av, blk_av, hav_ne0, hav_lu, hav_m0, hav_k, hav_ro, hav_sz, hav_al, hav_rb0⟩ :=
    hInit.2.2.2.2.2.2.2.2.2
  have hav_m : m.blocks b_av = some blk_av :=
    (hlg.1 b_av blk_av hav_m0 (herrno ▸ hav_ne0) hav_k).1 hav_ro
  have hav_rb : m.readBytes b_av 0 16 = some (Mem.encodeNull ++ Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0)) := by
    rw [readBytes_of_block_eq (hav_m.trans hav_m0.symm)]; exact hav_rb0
  have hco : coerceCallArgs m (amfTU_fn_AMF3CD_GetProp.params.map (·.ty)) false
      [(.ptr bcd ocd, .void), (.int .i32 idx, .void)] = some [.ptr bcd ocd, .int .i32 idx] := by
    have hp : castVal m (.ptr amf3CdTy) (.ptr bcd ocd) = some (.ptr bcd ocd) := by
      simp [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
    simp only [amfTU_fn_AMF3CD_GetProp, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
      List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      hp, castVal_i32_self, bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux]
  refine amf_direct_bridge hInit hdbg hlg (fun _ h => False.elim h)
    fn_AMF3CD_GetProp proto_AMF3CD_GetProp (by cbv) ?_
    (by decide) (by decide) (by decide) (by decide)
  intro n s _ hd
  refine wp_call_internal hd (hInit.2.2.1 ▸ fn_AMF3CD_GetProp) hco
    (pushCallParams_ptr_i32_exists (Or.inr ⟨bcd, ocd, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bid1, m2, hbid1, hnb2, hrd1, hne2, hpush1⟩ :=
    pushCallParams_ptr_step (el := amf3CdTy) (Or.inr ⟨bcd, ocd, rfl⟩) hpush
  obtain ⟨bid2, m3, hbid2, hnb3, hrd2, hne3, hpush2⟩ :=
    pushCallParams_i32_step hpush1
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m3 = m1 := by
    simpa [pushCallParams] using hpush2
  have hne12 : bid1 ≠ bid2 := by rw [hbid1, hbid2, hnb2]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hrd1' : Sem.readVal prog.tags m3 bid1 0 (.ptr amf3CdTy) = some (.ptr bcd ocd) := by
    rw [readVal_of_block_eq' (hne3 bid1 hne12)]; exact hrd1
  have hbcd_ne1 : bcd ≠ bid1 := hbid1 ▸ lt_next_ne hbcd
  have hbcd_ne2 : bcd ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hbcd
  have hav_ne1 : b_av ≠ bid1 := hbid1 ▸ lt_next_ne hav_m
  have hav_ne2 : b_av ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hav_m
  have hne_ci : ("cd" == "nIndex") = false := by decide
  have hlt0 := applyBinary_i32_lt_zero (cfg := strict) (tags := prog.tags) (m := m3) idx
  have hlu_av : (("nIndex", bid2, .int .i32) :: ("cd", bid1, .ptr amf3CdTy) ::
      (prog.fnStatics "AMF3CD_GetProp" ++ prog.globalEnv)).lookup "AV_empty" =
      some (b_av, .const_ avalTy) := by
    rw [hstat, List.nil_append, hgenv]
    have h1 : ("AV_empty" == "nIndex") = false := by decide
    have h2 : ("AV_empty" == "cd") = false := by decide
    simp only [List.lookup, h1, h2, hav_lu]
  have hcastPtr : ∀ (m' : Mem) (b : BlockId) (o : Int64), castVal m' (.ptr avalTy) (.ptr b o) = some (.ptr b o) := by
    intro m' b o; simp [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  have hszA : sizeofTy prog.tags (.structTy "AVal") = 16 := by rw [htags]; exact sizeof_AVal
  have halA : alignofTy prog.tags (.structTy "AVal") = 8 := by rw [htags]; exact alignof_AVal
  have hdoEmpty : ¬ (0 ≤ idx.toInt ∧ idx.toInt < num.toInt) →
      WP prog strict emptyExt n
        (.running (.stmt (.returnStmt (some (.cast (.ptr avalTy) (.addrOf (.var "AV_empty"))))))
          (("nIndex", bid2, .int .i32) :: ("cd", bid1, .ptr amf3CdTy) :: (prog.fnStatics "AMF3CD_GetProp" ++ prog.globalEnv))
          [] m3 os
          (.stmts [.returnStmt (some (.addrOf (.index (.arrow (.var "cd") "cd_props") (.var "nIndex"))))]
            (.blockEnd (("nIndex", bid2, .int .i32) :: ("cd", bid1, .ptr amf3CdTy) :: (prog.fnStatics "AMF3CD_GetProp" ++ prog.globalEnv))
              [bid2, bid1]
              (.callFrame env [] (.ptr avalTy) amfTU_fn_AMF3CD_GetProp.body [] .returnVal (.stop (.ptr avalTy))))))
        (fun rv m' os' =>
          (m.nextBlock ≤ m'.nextBlock ∧ ∀ b, (m.blocks b).isSome → ¬ False → m'.blocks b = m.blocks b) ∧
          ValHasCTy AMF3CD_GetProp_contract.retTy rv ∧
          AMF3CD_GetProp_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m
            [.ptr bcd ocd, .int .i32 idx] rv m' ()) := by
    intro hnotIn
    refine WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))
    refine wp_var_lval hlu_av ?_
    refine WP.of_exprPure rfl ?_
    refine wp_cast_rval (hcastPtr m3 b_av 0) ?_
    refine wp_return_val_top rfl rfl rfl (hcastPtr m3 b_av 0) (hcastPtr _ b_av 0)
      ⟨⟨by simp only [freeStack_nextBlock]; exact le_nextBlock_succ2 hnb2 hnb3, fun b hb _ => ?_⟩, Or.inr ⟨b_av, 0, rfl⟩, ?_⟩
    · have hne_b1 : b ≠ bid1 := hbid1 ▸ isSome_ne_next hb
      have hne_b2 : b ≠ bid2 := hbid2 ▸ hnb2 ▸ isSome_ne_next_succ hb
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne_b1, hne_b2]),
        freeStack_blocks_of_not_mem (by simp), hne3 b hne_b2, hne2 b hne_b1]
    · have hbeqAv : (((m3.freeStack []).freeStack [bid2, bid1]).freeStack []).blocks b_av = m.blocks b_av := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hav_ne1, hav_ne2]),
          freeStack_blocks_of_not_mem (by simp), hne3 b_av hav_ne2, hne2 b_av hav_ne1]
      have hbeqCd : (((m3.freeStack []).freeStack [bid2, bid1]).freeStack []).blocks bcd = m.blocks bcd := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbcd_ne1, hbcd_ne2]),
          freeStack_blocks_of_not_mem (by simp), hne3 bcd hbcd_ne2, hne2 bcd hbcd_ne1]
      refine ⟨⟨b_av, 0, blk_av, rfl, hbeqAv ▸ hav_m, ?_, ?_⟩, num, ?_, ?_⟩
      · rw [hszA, inBounds_iff, hav_sz]; decide
      · rw [halA, ← hav_al]; exact mem_isAligned_zero blk_av
      · rw [readField_of_block_eq hbeqCd]; exact hrnum
      · split
        · next h => exact False.elim (hnotIn ⟨by change 0 ≤ idx.toInt; exact h.1, by change idx.toInt < num.toInt; exact h.2⟩)
        · exact ⟨b_av, 0, rfl, (readBytes_of_block_eq hbeqAv).trans hav_rb⟩
  refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_)))
  refine wp_var_rval (by simp [List.lookup]) trivial hrd2 ?_
  refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
  refine wp_bin_rval hlt0 ?_
  by_cases hneg : idx.toInt < 0
  · refine wp_logOr_short (by simp only [hneg, ↓reduceIte]; exact isTruthy_i32_one) ?_
    refine wp_branch (b := true) isTruthy_i32_one ?_
    exact hdoEmpty (by omega)
  · have hflNum : fieldLayout? prog.tags amf3CdTy "cd_num" = some (20, .int .i32) := by
      rw [htags]; exact field_AMF3CD_num
    have hrnum3 : Sem.readVal prog.tags m3 bcd (Int64.ofInt (ocd.toInt + (20 : Nat))) (.int .i32) = some (.int .i32 num) := by
      rw [readVal_of_block_eq' (hne3 bcd hbcd_ne2), readVal_of_block_eq' (hne2 bcd hbcd_ne1)]
      simpa [readField?, htags, field_AMF3CD_num] using hrnum
    have hge := applyBinary_i32_ge_i32 (cfg := strict) (tags := prog.tags) (m := m3) idx num
    refine wp_logOr_rhs (by simp only [hneg, ↓reduceIte]; exact isTruthy_i32_zero) ?_
    refine WP.of_exprPure rfl ?_
    refine wp_var_rval (by simp [List.lookup]) trivial hrd2 ?_
    refine WP.of_exprPure rfl (WP.of_exprPure rfl ?_)
    refine wp_var_rval (by simp [List.lookup, hne_ci]) trivial hrd1' ?_
    refine wp_arrow_rval rfl hflNum trivial hrnum3 ?_
    refine wp_bin_rval hge ?_
    by_cases hge_c : idx.toInt ≥ num.toInt
    · refine wp_logOr_end (b := true) (by simp only [hge_c, ↓reduceIte]; exact isTruthy_i32_one) ?_
      refine wp_branch (b := true) isTruthy_i32_one ?_
      exact hdoEmpty (by omega)
    · have hpos : 0 < num.toInt := by omega
      obtain ⟨bp, op, blkp, hrprops, hbp, hinArr, halArr⟩ := hprops hpos
      have hbp_ne1 : bp ≠ bid1 := hbid1 ▸ lt_next_ne hbp
      have hbp_ne2 : bp ≠ bid2 := hbid2 ▸ hnb2 ▸ lt_next_ne_succ hbp
      have hbp3 : m3.blocks bp = some blkp := (hne3 bp hbp_ne2).trans ((hne2 bp hbp_ne1).trans hbp)
      have hflProps : fieldLayout? prog.tags amf3CdTy "cd_props" = some (24, .ptr avalTy) := by
        rw [htags]; exact field_AMF3CD_props
      have hrprops3 : Sem.readVal prog.tags m3 bcd (Int64.ofInt (ocd.toInt + (24 : Nat))) (.ptr avalTy) = some (.ptr bp op) := by
        rw [readVal_of_block_eq' (hne3 bcd hbcd_ne2), readVal_of_block_eq' (hne2 bcd hbcd_ne1)]
        simpa [readField?, htags, field_AMF3CD_props] using hrprops
      have hszA' : sizeofTy prog.tags avalTy = 16 := by rw [htags]; exact sizeof_avalTy
      have ⟨hop_lo, hop_hi⟩ := inBounds_iff.mp hinArr
      have hnew_lo : 0 ≤ op.toInt + idx.toInt * 16 := by omega
      have hnew_hi : op.toInt + idx.toInt * 16 + 16 ≤ (blkp.size : Int) := by
        have hidxN : idx.toInt = (idx.toInt.toNat : Int) := by omega
        have hopN : op.toInt = (op.toInt.toNat : Int) := by omega
        have hnumN : num.toInt = (num.toInt.toNat : Int) := by omega
        have hmul : (idx.toInt.toNat + 1) * 16 ≤ num.toInt.toNat * 16 := Nat.mul_le_mul_right 16 (by omega)
        have hnat : op.toInt.toNat + (idx.toInt.toNat + 1) * 16 ≤ blkp.size := by
          have hhi2 : op.toInt.toNat + num.toInt.toNat * 16 ≤ blkp.size := hop_hi
          omega
        rw [hidxN, hopN]; omega
      have hptrAdd : evalPtrAdd strict prog.tags m3 (.ptr bp op) avalTy idx.toInt =
          some (.ptr bp (Int64.ofInt (op.toInt + idx.toInt * 16))) := by
        unfold evalPtrAdd
        have h16 : (max 1 (sizeofTy prog.tags avalTy) : Int) = 16 := by rw [hszA']; rfl
        simp only [strict, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hbp3, h16, bind, Option.bind,
          pure, Pure.pure]
        have hgd : (decide (0 ≤ op.toInt + idx.toInt * 16) &&
            decide (op.toInt + idx.toInt * 16 ≤ (blkp.size : Int))) = true := by
          rw [decide_eq_true hnew_lo, decide_eq_true (by omega)]; rfl
        simp [hgd]
      refine wp_logOr_end (b := false) (by simp only [hge_c, ↓reduceIte]; exact isTruthy_i32_zero) ?_
      refine wp_branch (b := false) isTruthy_i32_zero ?_
      refine WP.of_det rfl (WP.of_det rfl (WP.of_exprPure rfl (WP.of_exprPure rfl (WP.of_exprPure rfl ?_))))
      refine wp_var_rval (by simp [List.lookup, hne_ci]) trivial hrd1' ?_
      refine wp_arrow_rval rfl hflProps trivial hrprops3 ?_
      refine WP.of_exprPure rfl ?_
      refine wp_var_rval (by simp [List.lookup]) trivial hrd2 ?_
      refine wp_index_lval rfl hptrAdd ?_
      refine WP.of_exprPure rfl ?_
      refine wp_return_val_top rfl rfl rfl (hcastPtr m3 bp _) (hcastPtr _ bp _)
        ⟨⟨by simp only [freeStack_nextBlock]; exact le_nextBlock_succ2 hnb2 hnb3, fun b hb _ => ?_⟩, Or.inr ⟨bp, _, rfl⟩, ?_⟩
      · have hne_b1 : b ≠ bid1 := hbid1 ▸ isSome_ne_next hb
        have hne_b2 : b ≠ bid2 := hbid2 ▸ hnb2 ▸ isSome_ne_next_succ hb
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne_b1, hne_b2]),
          freeStack_blocks_of_not_mem (by simp), hne3 b hne_b2, hne2 b hne_b1]
      · have hbeqP : (((m3.freeStack []).freeStack [bid2, bid1]).freeStack []).blocks bp = m.blocks bp := by
          rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbp_ne1, hbp_ne2]),
            freeStack_blocks_of_not_mem (by simp), hne3 bp hbp_ne2, hne2 bp hbp_ne1]
        have hbeqCd : (((m3.freeStack []).freeStack [bid2, bid1]).freeStack []).blocks bcd = m.blocks bcd := by
          rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbcd_ne1, hbcd_ne2]),
            freeStack_blocks_of_not_mem (by simp), hne3 bcd hbcd_ne2, hne2 bcd hbcd_ne1]
        have htoNew : (Int64.ofInt (op.toInt + idx.toInt * 16)).toInt = op.toInt + idx.toInt * 16 := by
          have hlt := blkp.sizeLt
          have : op.toInt + idx.toInt * 16 = (((op.toInt + idx.toInt * 16).toNat : Nat) : Int) := by omega
          rw [this, int64_ofNat_toInt (by omega)]
        have hinRet : Mem.inBounds blkp (Int64.ofInt (op.toInt + idx.toInt * 16)) 16 = true := by
          rw [inBounds_iff, htoNew]; omega
        have halRet : Mem.isAligned blkp (Int64.ofInt (op.toInt + idx.toInt * 16)) 8 = true := by
          unfold Mem.isAligned at halArr ⊢
          simp only [htoNew, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halArr ⊢
          refine ⟨⟨by omega, by decide⟩, ?_⟩
          have htn : (op.toInt + idx.toInt * 16).toNat = op.toInt.toNat + idx.toInt.toNat * 16 := by omega
          rw [htn]; omega
        refine ⟨⟨bp, _, blkp, rfl, hbeqP ▸ hbp, hszA ▸ hinRet, halA ▸ halRet⟩, num, ?_, ?_⟩
        · rw [readField_of_block_eq hbeqCd]; exact hrnum
        · split
          · exact ⟨bp, op, (readField_of_block_eq hbeqCd).trans hrprops, rfl⟩
          · next h => exact False.elim (h ⟨by change 0 ≤ idx.toInt; omega, by change idx.toInt < num.toInt; omega⟩)

end Rtmpdump.Proof.Amf.Props
