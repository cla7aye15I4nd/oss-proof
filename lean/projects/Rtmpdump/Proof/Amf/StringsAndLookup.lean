import Rtmpdump.Proof.Amf.Codec

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-!
# Verified `WPTermSep` Proofs for `librtmp/amf.c` String & Named Encoders (Wave D)

1. `AMF_EncodeString`
2. `AMF_EncodeNamedString`
3. `AMF_EncodeNamedNumber`
4. `AMF_EncodeNamedBoolean`
-/

namespace Rtmpdump.Proof.Amf.StringsAndLookup

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open SepLogic.PCM.ApiTemplate SepLogic.PCM.LoopFreeTerm SepLogic.PCM.ContractBridge
open Rtmpdump.Spec Rtmpdump.Amf Rtmpdump.External.Strings Rtmpdump.Proof.Amf Rtmpdump.Proof.Amf.Props
  Rtmpdump.Proof.Amf.Codec

/-! ## 1. Program Facts & `memExt` Bridge -/

theorem fn_AMF_EncodeString : baseProg.fns "AMF_EncodeString" = some amfTU_fn_AMF_EncodeString := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_EncodeString : baseProg.fnProtos "AMF_EncodeString" =
    some (amfTU_fn_AMF_EncodeString.retTy, amfTU_fn_AMF_EncodeString.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_EncodeNamedString : baseProg.fns "AMF_EncodeNamedString" = some amfTU_fn_AMF_EncodeNamedString := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_EncodeNamedString : baseProg.fnProtos "AMF_EncodeNamedString" =
    some (amfTU_fn_AMF_EncodeNamedString.retTy, amfTU_fn_AMF_EncodeNamedString.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_EncodeNamedNumber : baseProg.fns "AMF_EncodeNamedNumber" = some amfTU_fn_AMF_EncodeNamedNumber := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_EncodeNamedNumber : baseProg.fnProtos "AMF_EncodeNamedNumber" =
    some (amfTU_fn_AMF_EncodeNamedNumber.retTy, amfTU_fn_AMF_EncodeNamedNumber.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_EncodeNamedBoolean : baseProg.fns "AMF_EncodeNamedBoolean" = some amfTU_fn_AMF_EncodeNamedBoolean := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_EncodeNamedBoolean : baseProg.fnProtos "AMF_EncodeNamedBoolean" =
    some (amfTU_fn_AMF_EncodeNamedBoolean.retTy, amfTU_fn_AMF_EncodeNamedBoolean.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_memcpy_none : baseProg.fns "memcpy" = none := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_memcpy : baseProg.fnProtos "memcpy" =
    some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)], false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem amf_mem_bridge {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {fnName : String} {fn : FnDef} {args : List Val}
    {allowed : BlockSet} {retTy : CTy} {Post : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hdisj : ∀ b, allowed b → ¬ LibGlobals os0.errnoBlk m0 b)
    (hproto : baseProg.fnProtos fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hwpt : ∀ s,
      callState prog env m os fnName args = some s →
      stepDet prog strict s =
        some (.callFn fnName (.fnPtr fn.retTy (fn.params.map (·.ty)) false)
          (args.map (·, .void)) [] .returnVal env [] m os (.stop fn.retTy)) →
      WPTermSep prog strict memExt s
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
        LogGlobals prog.tags env os0.errnoBlk m0 m' :=
  amf_term_bridge (extSyms := memExtSyms) hInit hdbg hlg hdisj
    (fun s hs => by
      simp only [memExtSyms, coveredSymbols, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    memExt_oob (memExt_newBlocksOk allowed) hproto hwpt h1 h2 h3 h4

/-! ## 2. Reusable `WPTermSep` Combinators & Memory Helpers -/

theorem wpt_logAnd_short {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {ty : CTy} {r : CExpr} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some false)
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v ty) (.logAndF r :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; simp [ht]) hk

theorem wpt_logAnd_rhs {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {ty : CTy} {r : CExpr} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some true)
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.eval .rval r (.logAndEndF :: fs)) ctx []) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v ty) (.logAndF r :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; simp [ht]) hk

theorem wpt_logAnd_end {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {ty : CTy} {b : Bool} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some b)
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (.int .i32 (if b then 1 else 0)) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v ty) (.logAndEndF :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; simp [ht]) hk

theorem wpt_assign_bin_scalar {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {op : AssignOp} {bop : BinOp} {b : BlockId} {off : Int64} {lty rty : CTy}
    {oldV v nv cv : Val} {rt : CTy} {m m' : Mem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hop : assignOpToBin? op = some bop)
    (hconf : mods.conflicts b off (sizeofTy prog.tags lty) = false)
    (hrd : Sem.readVal prog.tags m b off lty = some oldV)
    (hbin : applyBinary cfg prog.tags m bop oldV lty v rty = some (nv, rt))
    (hcast : castVal m lty nv = some cv)
    (hwr : Sem.writeVal m b off lty cv = some m')
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval cv lty) fs) ctx (⟨b, off, sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ)
    (hscalar : match lty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .bool | .flt _ => True | _ => False := by trivial) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v rty) (.assignRhsF op b off lty :: fs)) ctx mods) env blks m os k) Φ := by
  refine WPTermSep.of_exprPure ?_ hk
  dsimp only [stepExprPure]
  simp only [hconf, Bool.not_false, guard_true, hop, hrd, hbin, bind, Option.bind, pure, Pure.pure, writePlace]
  cases hu : lty.unqual <;> simp only [hu] at hscalar
  all_goals first
    | exact False.elim hscalar
    | simp only [hcast, hwr]

private theorem extOk_memcpy_inv {bd bs : BlockId} {od os_ : Int64} {n : Nat}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "memcpy" [.ptr bd od, .ptr bs os_, .int .u64 (BitVec.ofNat 64 n)] m os ret m' os') :
    ∃ n' bytes, (BitVec.ofNat 64 n').toNat = (BitVec.ofNat 64 n).toNat ∧
      ret = .ptr bd od ∧ os' = os ∧
      m.readBytes bs os_ n' = some bytes ∧ m.writeBytes bd od bytes = some m' := by
  generalize hsym : ("memcpy" : String) = sym at h
  generalize harg : ([Val.ptr bd od, Val.ptr bs os_, Val.int .u64 (BitVec.ofNat 64 n)] : List Val) = args at h
  cases h with
  | memcpy_ok _ _ _ _ n' bytes _ _ _ _ hrd hwr =>
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at harg
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hbvEq⟩ := harg
    have hbv : (BitVec.ofNat 64 n').toNat = (BitVec.ofNat 64 n).toNat :=
      congrArg (fun v => match v with | Val.int _ bv => bv.toNat | _ => 0) hbvEq.symm
    exact ⟨n', bytes, hbv, rfl, rfl, hrd, hwr⟩
  | lseek_ok _ hfn _ _ _ _ _ _ _ _ _ _ => rcases hfn with rfl | rfl <;> exact absurd hsym (by decide)
  | printf_zero _ hfn _ _ _ _ _ _ _ _ _ _ _ _ => rcases hfn with rfl | rfl <;> exact absurd hsym (by decide)
  | printf_ok _ hfn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rcases hfn with rfl | rfl <;> exact absurd hsym (by decide)
  | _ => exact absurd hsym (by decide)

theorem wpt_call_memcpy {prog : Prog} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont} {fnTy : CTy} {argVals : List (Val × CTy)}
    {bd bs : BlockId} {od os_ : Int64} {n : Nat} {blkD blkS : Block} {raw : List MemByte}
    {s : RunState} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog strict s = some (.callFn "memcpy" fnTy argVals fs ctx env blks m os k))
    (hnfn : prog.fns "memcpy" = none)
    (hsig : fnTy.unqual = .fnPtr (.ptr .void) [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false)
    (hco : coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false argVals =
      some [.ptr bd od, .ptr bs os_, .int .u64 (BitVec.ofNat 64 n)])
    (hdis : Libc.ptrDisjointOrEq bd od bs os_ n = true)
    (hbd : m.blocks bd = some blkD) (hpD : blkD.perm = .rw) (hinD : Mem.inBounds blkD od n = true)
    (hbs : m.blocks bs = some blkS) (hrd : m.readBytes bs os_ n = some raw)
    (hk : ∀ m' blkD',
      m.writeBytes bd od raw = some m' →
      m'.blocks bd = some blkD' →
      blkD'.size = blkD.size → blkD'.perm = .rw → blkD'.align = blkD.align →
      blkD'.baseAddr = blkD.baseAddr →
      m'.nextBlock = m.nextBlock →
      (∀ x, x ≠ bd → m'.blocks x = m.blocks x) →
      (∀ i, i < od.toInt.toNat ∨ od.toInt.toNat + n ≤ i → blkD'.bytes i = blkD.bytes i) →
      m'.readBytes bd od n = some raw →
      WPTermSep prog strict memExt (.running (.expr (.ret (.rval (.ptr bd od) (.ptr .void)) fs) ctx []) env blks m' os k) Φ) :
    WPTermSep prog strict memExt s Φ := by
  have hlenRaw : raw.length = n := by
    unfold Mem.readBytes at hrd
    rw [hbs] at hrd; simp only [bind, Option.bind, pure, Pure.pure] at hrd
    cases hin : Mem.inBounds blkS os_ n with
    | false => simp [hin, guard] at hrd
    | true => simp only [hin, guard_true, Option.some.injEq] at hrd; rw [← hrd]; simp
  obtain ⟨m0', hwr0⟩ := writeBytes_eq_some hbd hpD (hlenRaw.symm ▸ hinD)
  have hmemIn : "memcpy" ∈ memExtSyms := by decide
  have hex0 : memExt "memcpy" [.ptr bd od, .ptr bs os_, .int .u64 (BitVec.ofNat 64 n)] m os (.ok (.ptr bd od) m0' os) := by
    simp only [memExt, restrictExt, hmemIn, ↓reduceIte, Libc.ExtStep]
    exact Libc.ExtOk.memcpy_ok bd bs od os_ n raw m m0' os hdis hrd hwr0
  have hnoub : ¬ memExt "memcpy" [.ptr bd od, .ptr bs os_, .int .u64 (BitVec.ofNat 64 n)] m os .ub := by
    simp only [memExt, restrictExt, hmemIn, ↓reduceIte, Libc.ExtStep]
    intro h; exact h ⟨.ptr bd od, m0', os, Libc.ExtOk.memcpy_ok bd bs od os_ n raw m m0' os hdis hrd hwr0⟩
  refine wpt_call_ext hd hnfn hsig hco ⟨.ptr bd od, m0', os, hex0⟩ hnoub ?_
  intro ret m' os' hext
  simp only [memExt, restrictExt, hmemIn, ↓reduceIte, Libc.ExtStep] at hext
  obtain ⟨n', bytes', hbv, rfl, rfl, hrd', hwr'⟩ := extOk_memcpy_inv hext
  have hn_lt : n < 2 ^ 64 := by
    have hinS : Mem.inBounds blkS os_ n = true := by
      unfold Mem.readBytes at hrd; rw [hbs] at hrd; simp only [bind, Option.bind, pure, Pure.pure] at hrd
      cases hin : Mem.inBounds blkS os_ n with
      | false => simp [hin, guard] at hrd
      | true => rfl
    have := (inBounds_iff.mp hinS).2
    have hlt := blkS.sizeLt; rw [ptrDiffLimit_val] at hlt; omega
  have hn'_lt : n' < 2 ^ 64 := by
    have hinS' : Mem.inBounds blkS os_ n' = true := by
      unfold Mem.readBytes at hrd'; rw [hbs] at hrd'; simp only [bind, Option.bind, pure, Pure.pure] at hrd'
      cases hin : Mem.inBounds blkS os_ n' with
      | false => simp [hin, guard] at hrd'
      | true => rfl
    have := (inBounds_iff.mp hinS').2
    have hlt := blkS.sizeLt; rw [ptrDiffLimit_val] at hlt; omega
  have hn_eq : n' = n := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn'_lt, Nat.mod_eq_of_lt hn_lt] at hbv
    exact hbv
  subst n'
  rw [hrd] at hrd'; cases hrd'
  have hbd' := writeBytes_blocks_eq hbd hwr'
  have hrdSelf : m'.readBytes bd od n = some raw := by
    have := readBytes_writeBytes_same hbd hwr'; rwa [hlenRaw] at this
  refine hk m' _ hwr' hbd' rfl hpD rfl rfl (writeBytes_nextBlock_eq hwr')
    (fun x hx => writeBytes_blocks_ne hwr' hx) ?_ hrdSelf
  intro i hi
  have hnc : ¬ (od.toInt.toNat ≤ i ∧ i < od.toInt.toNat + raw.length) := by rw [hlenRaw]; omega
  simp only [hnc, ↓reduceIte]

/-! ### Additional `pushCallParams` & Frame Helpers -/

theorem pushCallParams_ptr3_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm1 nm2 nm3 : String} {el1 el2 el3 : CTy} {v1 v2 v3 : Val} {env : Env} {blks : List BlockId}
    (hv1 : v1 = .null ∨ ∃ pb po, v1 = .ptr pb po)
    (hv2 : v2 = .null ∨ ∃ pb po, v2 = .ptr pb po)
    (hv3 : v3 = .null ∨ ∃ pb po, v3 = .ptr pb po) :
    ∃ base e' bs' m', pushCallParams tags m base idx
      [({ name := nm1, ty := .ptr el1 }, v1), ({ name := nm2, ty := .ptr el2 }, v2),
       ({ name := nm3, ty := .ptr el3 }, v3)] env blks = some (e', bs', m') := by
  refine ⟨fun _ => 0, ?_⟩
  have hba8 : (0 : UInt64).toNat % 8 = 0 := by decide
  unfold pushCallParams
  have hsz1 : max 1 (sizeofTy tags (.ptr el1)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal1 : max 1 (alignofTy tags (.ptr el1)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz1, hal1, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m1, hwr1, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m) (el := el1) hba8 hv1
  rw [hwr1]; simp only [Option.bind]; unfold pushCallParams
  have hsz2 : max 1 (sizeofTy tags (.ptr el2)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal2 : max 1 (alignofTy tags (.ptr el2)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz2, hal2, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m2, hwr2, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m1) (el := el2) hba8 hv2
  rw [hwr2]; simp only [Option.bind]; unfold pushCallParams
  have hsz3 : max 1 (sizeofTy tags (.ptr el3)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal3 : max 1 (alignofTy tags (.ptr el3)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz3, hal3, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m3, hwr3, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m2) (el := el3) hba8 hv3
  rw [hwr3]; exact ⟨_, _, m3, rfl⟩

theorem pushCallParams_ptr4_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm1 nm2 nm3 nm4 : String} {el1 el2 el3 el4 : CTy} {v1 v2 v3 v4 : Val} {env : Env} {blks : List BlockId}
    (hv1 : v1 = .null ∨ ∃ pb po, v1 = .ptr pb po)
    (hv2 : v2 = .null ∨ ∃ pb po, v2 = .ptr pb po)
    (hv3 : v3 = .null ∨ ∃ pb po, v3 = .ptr pb po)
    (hv4 : v4 = .null ∨ ∃ pb po, v4 = .ptr pb po) :
    ∃ base e' bs' m', pushCallParams tags m base idx
      [({ name := nm1, ty := .ptr el1 }, v1), ({ name := nm2, ty := .ptr el2 }, v2),
       ({ name := nm3, ty := .ptr el3 }, v3), ({ name := nm4, ty := .ptr el4 }, v4)] env blks = some (e', bs', m') := by
  refine ⟨fun _ => 0, ?_⟩
  have hba8 : (0 : UInt64).toNat % 8 = 0 := by decide
  unfold pushCallParams
  have hsz1 : max 1 (sizeofTy tags (.ptr el1)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal1 : max 1 (alignofTy tags (.ptr el1)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz1, hal1, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m1, hwr1, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m) (el := el1) hba8 hv1
  rw [hwr1]; simp only [Option.bind]
  obtain ⟨base', e', bs', m', hp'⟩ := pushCallParams_ptr3_exists (tags := tags) (m := m1) (idx := idx + 1)
    (nm1 := nm2) (nm2 := nm3) (nm3 := nm4) (el1 := el2) (el2 := el3) (el3 := el4)
    (env := (nm1, (m.alloc 8 8 .rw .stack 0 (fun _ => .undef) (by decide) (by decide) hba8).1, .ptr el1) :: env)
    (blks := (m.alloc 8 8 .rw .stack 0 (fun _ => .undef) (by decide) (by decide) hba8).1 :: blks) hv2 hv3 hv4
  -- `pushCallParams_ptr3_exists` used `fun _ => 0`, so we just unfold inline:
  unfold pushCallParams
  have hsz2 : max 1 (sizeofTy tags (.ptr el2)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal2 : max 1 (alignofTy tags (.ptr el2)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz2, hal2, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m2, hwr2, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m1) (el := el2) hba8 hv2
  rw [hwr2]; simp only [Option.bind]; unfold pushCallParams
  have hsz3 : max 1 (sizeofTy tags (.ptr el3)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal3 : max 1 (alignofTy tags (.ptr el3)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz3, hal3, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m3, hwr3, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m2) (el := el3) hba8 hv3
  rw [hwr3]; simp only [Option.bind]; unfold pushCallParams
  have hsz4 : max 1 (sizeofTy tags (.ptr el4)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal4 : max 1 (alignofTy tags (.ptr el4)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz4, hal4, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m4, hwr4, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m3) (el := el4) hba8 hv4
  rw [hwr4]; exact ⟨_, _, m4, rfl⟩

theorem pushCallParams_ptr3_f64_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm1 nm2 nm3 nm4 : String} {el1 el2 el3 : CTy} {v1 v2 v3 : Val} {bits : BitVec 64} {env : Env} {blks : List BlockId}
    (hv1 : v1 = .null ∨ ∃ pb po, v1 = .ptr pb po)
    (hv2 : v2 = .null ∨ ∃ pb po, v2 = .ptr pb po)
    (hv3 : v3 = .null ∨ ∃ pb po, v3 = .ptr pb po) :
    ∃ base e' bs' m', pushCallParams tags m base idx
      [({ name := nm1, ty := .ptr el1 }, v1), ({ name := nm2, ty := .ptr el2 }, v2),
       ({ name := nm3, ty := .ptr el3 }, v3), ({ name := nm4, ty := .flt .f64 }, .int .u64 bits)] env blks =
        some (e', bs', m') := by
  refine ⟨fun _ => 0, ?_⟩
  have hba8 : (0 : UInt64).toNat % 8 = 0 := by decide
  unfold pushCallParams
  have hsz1 : max 1 (sizeofTy tags (.ptr el1)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal1 : max 1 (alignofTy tags (.ptr el1)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz1, hal1, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m1, hwr1, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m) (el := el1) hba8 hv1
  rw [hwr1]; simp only [Option.bind]; unfold pushCallParams
  have hsz2 : max 1 (sizeofTy tags (.ptr el2)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal2 : max 1 (alignofTy tags (.ptr el2)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz2, hal2, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m2, hwr2, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m1) (el := el2) hba8 hv2
  rw [hwr2]; simp only [Option.bind]; unfold pushCallParams
  have hsz3 : max 1 (sizeofTy tags (.ptr el3)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal3 : max 1 (alignofTy tags (.ptr el3)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz3, hal3, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m3, hwr3, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m2) (el := el3) hba8 hv3
  rw [hwr3]; simp only [Option.bind]; unfold pushCallParams
  have hsz4 : max 1 (sizeofTy tags (.flt .f64)) = 8 := by unfold sizeofTy sizeofAux; rfl
  have hal4 : max 1 (alignofTy tags (.flt .f64)) = 8 := by unfold alignofTy alignofAux; rfl
  simp only [hsz4, hal4, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m4, hwr4, _, _, _, _, _, _⟩ := writeVal_readVal_stack_f64 (tags := tags) (m := m3) (bits := bits) hba8
  rw [hwr4]; exact ⟨_, _, m4, rfl⟩

theorem pushCallParams_ptr3_i32_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm1 nm2 nm3 nm4 : String} {el1 el2 el3 : CTy} {v1 v2 v3 : Val} {bv4 : BitVec 32} {env : Env} {blks : List BlockId}
    (hv1 : v1 = .null ∨ ∃ pb po, v1 = .ptr pb po)
    (hv2 : v2 = .null ∨ ∃ pb po, v2 = .ptr pb po)
    (hv3 : v3 = .null ∨ ∃ pb po, v3 = .ptr pb po) :
    ∃ base e' bs' m', pushCallParams tags m base idx
      [({ name := nm1, ty := .ptr el1 }, v1), ({ name := nm2, ty := .ptr el2 }, v2),
       ({ name := nm3, ty := .ptr el3 }, v3), ({ name := nm4, ty := .int .i32 }, .int .i32 bv4)] env blks =
        some (e', bs', m') := by
  refine ⟨fun _ => 0, ?_⟩
  have hba8 : (0 : UInt64).toNat % 8 = 0 := by decide
  have hba4 : (0 : UInt64).toNat % 4 = 0 := by decide
  unfold pushCallParams
  have hsz1 : max 1 (sizeofTy tags (.ptr el1)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal1 : max 1 (alignofTy tags (.ptr el1)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz1, hal1, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m1, hwr1, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m) (el := el1) hba8 hv1
  rw [hwr1]; simp only [Option.bind]; unfold pushCallParams
  have hsz2 : max 1 (sizeofTy tags (.ptr el2)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal2 : max 1 (alignofTy tags (.ptr el2)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz2, hal2, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m2, hwr2, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m1) (el := el2) hba8 hv2
  rw [hwr2]; simp only [Option.bind]; unfold pushCallParams
  have hsz3 : max 1 (sizeofTy tags (.ptr el3)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal3 : max 1 (alignofTy tags (.ptr el3)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz3, hal3, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m3, hwr3, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m2) (el := el3) hba8 hv3
  rw [hwr3]; simp only [Option.bind]; unfold pushCallParams
  have hsz4 : max 1 (sizeofTy tags (.int .i32)) = 4 := by unfold sizeofTy sizeofAux; rfl
  have hal4 : max 1 (alignofTy tags (.int .i32)) = 4 := by unfold alignofTy alignofAux; rfl
  simp only [hsz4, hal4, CTy.stripConst, show (4 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 4 by decide, hba4, ↓reduceDIte]
  obtain ⟨m4, hwr4, _, _, _, _⟩ := writeVal_readVal_stack_i32 (tags := tags) (m := m3) (bv := bv4) hba4
  rw [hwr4]; exact ⟨_, _, m4, rfl⟩

theorem readBytes_of_slice_eq {m m' : Mem} {b : BlockId} {o : Int64} {n : Nat} {blk blk' : Block}
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hsz : blk'.size = blk.size)
    (hby : ∀ i, o.toInt.toNat ≤ i → i < o.toInt.toNat + n → blk'.bytes i = blk.bytes i) :
    m'.readBytes b o n = m.readBytes b o n := by
  unfold Mem.readBytes
  rw [hb, hb']; simp only [bind, Option.bind, pure, Pure.pure]
  have hinEq : Mem.inBounds blk' o n = Mem.inBounds blk o n := by
    simp only [Mem.inBounds, hsz]
  rw [hinEq]
  cases hin : Mem.inBounds blk o n with
  | false => rfl
  | true =>
    simp only [guard_true, Option.some.injEq]
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.getElem_map, List.getElem_range]
      have hin_i : i < n := by simp at hi1; exact hi1
      exact hby (o.toInt.toNat + i) (Nat.le_add_right _ _) (by omega)

theorem readBytes_pres_of_disj {m m' : Mem} {bw bt : BlockId} {ow ot : Int64} {nw nt : Nat}
    {blkw blkw' : Block}
    (hbw : m.blocks bw = some blkw) (hbw' : m'.blocks bw = some blkw')
    (hszw : blkw'.size = blkw.size)
    (hne : ∀ x, (m.blocks x).isSome → x ≠ bw → m'.blocks x = m.blocks x)
    (hbyw : ∀ i, i < ow.toInt.toNat ∨ ow.toInt.toNat + nw ≤ i → blkw'.bytes i = blkw.bytes i)
    (hdisj : AmfDisjRange (.ptr bw ow) nw (.ptr bt ot) nt)
    (hloW : 0 ≤ ow.toInt) (hloT : 0 ≤ ot.toInt)
    (hbtLive : (m.blocks bt).isSome) :
    m'.readBytes bt ot nt = m.readBytes bt ot nt := by
  by_cases hsame : bt = bw
  · subst bt
    refine readBytes_of_slice_eq hbw hbw' hszw fun i hi1 hi2 => ?_
    have hdj := hdisj bw ow bw ot rfl rfl
    rcases hdj with hne' | hle1 | hle2
    · exact False.elim (hne' rfl)
    · exact hbyw i (Or.inr (by omega))
    · exact hbyw i (Or.inl (by omega))
  · unfold Mem.readBytes
    rw [hne bt hbtLive hsame]

private theorem freeStack_nil_eq (m : Mem) : m.freeStack [] = m := by
  cases m; simp [Mem.freeStack]

private theorem blocks_isSome_of_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Int64} {ty : CTy} {v : Val}
    (h : Sem.readVal tags m b o ty = some v)
    (hty : ty.unqual = .int .i32 ∨ ty.unqual = .flt .f64 ∨ ∃ el, ty.unqual = .ptr el := by
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr ⟨_, rfl⟩)) :
    (m.blocks b).isSome = true := by
  cases hb : m.blocks b with
  | none =>
    exfalso
    unfold Sem.readVal at h
    rcases hty with hu | hu | ⟨el, hu⟩ <;> simp [hu, CTy.intKind?, CTy.unqual, fltIntKind?, hb, bind, Option.bind] at h
  | some _ => rfl

theorem readVal_pres_of_disj {tags : TypeEnv} {m m' : Mem} {bw bt : BlockId} {ow ot : Int64} {nw : Nat}
    {ty : CTy} {blkw blkw' : Block}
    (hbw : m.blocks bw = some blkw) (hbw' : m'.blocks bw = some blkw')
    (hszw : blkw'.size = blkw.size) (hbaw : blkw'.baseAddr = blkw.baseAddr)
    (hne : ∀ x, (m.blocks x).isSome → x ≠ bw → m'.blocks x = m.blocks x)
    (hbyw : ∀ i, i < ow.toInt.toNat ∨ ow.toInt.toNat + nw ≤ i → blkw'.bytes i = blkw.bytes i)
    (hdisj : AmfDisjRange (.ptr bw ow) nw (.ptr bt ot) (sizeofTy tags ty))
    (hloW : 0 ≤ ow.toInt) (hloT : 0 ≤ ot.toInt)
    (hbtLive : (m.blocks bt).isSome)
    (hty : ty = .int .i32 ∨ ∃ el, ty = .ptr el) :
    Sem.readVal tags m' bt ot ty = Sem.readVal tags m bt ot ty := by
  by_cases hsame : bt = bw
  · subst bt
    have hdj := hdisj bw ow bw ot rfl rfl
    have halEq : ∀ a, Mem.isAligned blkw' ot a = Mem.isAligned blkw ot a := fun a => by
      unfold Mem.isAligned; rw [hbaw]
    rcases hty with rfl | ⟨el, rfl⟩
    · have hsz : sizeofTy tags (.int .i32) = 4 := by unfold sizeofTy sizeofAux; rfl
      have hrb : m'.readBytes bw ot IntKind.i32.bytes = m.readBytes bw ot IntKind.i32.bytes :=
        readBytes_of_slice_eq hbw hbw' hszw fun i hi1 hi2 => by
          rcases hdj with h | h | h
          · exact False.elim (h rfl)
          · exact hbyw i (Or.inr (by omega))
          · exact hbyw i (Or.inl (by change i < ot.toInt.toNat + 4 at hi2; omega))
      unfold Sem.readVal
      simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hbw, hbw', halEq, hrb]
    · have hsz : sizeofTy tags (.ptr el) = 8 := by unfold sizeofTy sizeofAux; rfl
      have hrb : m'.readBytes bw ot 8 = m.readBytes bw ot 8 :=
        readBytes_of_slice_eq hbw hbw' hszw fun i hi1 hi2 => by
          rcases hdj with h | h | h
          · exact False.elim (h rfl)
          · exact hbyw i (Or.inr (by omega))
          · exact hbyw i (Or.inl (by omega))
      unfold Sem.readVal
      simp only [CTy.unqual, bind, Option.bind, hbw, hbw', halEq, hrb]
  · exact readVal_of_block_eq' (hne bt hbtLive hsame)

theorem readAVal_pres_of_disj {m m' : Mem} {bw bav : BlockId} {ow oav : Int64} {nw : Nat}
    {blkw blkw' blkAv : Block}
    (hbw : m.blocks bw = some blkw) (hbw' : m'.blocks bw = some blkw')
    (hszw : blkw'.size = blkw.size) (hbaw : blkw'.baseAddr = blkw.baseAddr)
    (hne : ∀ x, (m.blocks x).isSome → x ≠ bw → m'.blocks x = m.blocks x)
    (hbyw : ∀ i, i < ow.toInt.toNat ∨ ow.toInt.toNat + nw ≤ i → blkw'.bytes i = blkw.bytes i)
    (hbav : m.blocks bav = some blkAv) (hinAv : Mem.inBounds blkAv oav 16 = true)
    (hdisj : AmfDisjRange (.ptr bw ow) nw (.ptr bav oav) 16)
    (hloW : 0 ≤ ow.toInt) :
    Sem.readVal baseTags m' bav oav (.ptr (.int .i8)) = Sem.readVal baseTags m bav oav (.ptr (.int .i8)) ∧
    Sem.readVal baseTags m' bav (Int64.ofInt (oav.toInt + (8 : Nat))) (.int .i32) =
      Sem.readVal baseTags m bav (Int64.ofInt (oav.toInt + (8 : Nat))) (.int .i32) := by
  obtain ⟨hloAv, hhiAv⟩ := inBounds_iff.mp hinAv
  have h8 : (Int64.ofInt (oav.toInt + (8 : Nat))).toInt = oav.toInt + 8 :=
    int64_add_nat_toInt (k := 8) hloAv (by omega) blkAv.sizeLt
  have hlive : (m.blocks bav).isSome := by rw [hbav]; rfl
  have hszP : sizeofTy baseTags (.ptr (.int .i8)) = 8 := by cbv
  have hszI : sizeofTy baseTags (.int .i32) = 4 := by cbv
  constructor
  · refine readVal_pres_of_disj (tags := baseTags) hbw hbw' hszw hbaw hne hbyw ?_ hloW hloAv hlive (Or.inr ⟨_, rfl⟩)
    intro b1 o1 b2 o2 h1 h2; cases h1; cases h2
    rw [hszP]
    have hdj := hdisj bw ow bav oav rfl rfl
    rcases hdj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by omega))
  · refine readVal_pres_of_disj (tags := baseTags) hbw hbw' hszw hbaw hne hbyw ?_ hloW (by omega) hlive (Or.inl rfl)
    intro b1 o1 b2 o2 h1 h2; cases h1; cases h2
    rw [hszI]
    have hdj := hdisj bw ow bav oav rfl rfl
    rcases hdj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h8]; omega))
    · exact Or.inr (Or.inr (by rw [h8]; omega))

theorem disjRange_sub {b : BlockId} {o1 o2 : Int64} {n1 n2 : Nat} {p : Val} {np : Nat}
    (h : AmfDisjRange (.ptr b o1) n1 p np)
    (hlo : o1.toInt ≤ o2.toInt) (hhi : o2.toInt + n2 ≤ o1.toInt + n1) :
    AmfDisjRange (.ptr b o2) n2 p np := by
  intro b1 x1 b2 x2 h1 h2; cases h1
  rcases h b o1 b2 x2 rfl h2 with hne | hle1 | hle2
  · exact Or.inl hne
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

theorem ptrDisjointOrEq_of_disjRange {b1 b2 : BlockId} {o1 o2 : Int64} {n : Nat}
    (h : AmfDisjRange (.ptr b1 o1) n (.ptr b2 o2) n) :
    Libc.ptrDisjointOrEq b1 o1 b2 o2 n = true := by
  unfold Libc.ptrDisjointOrEq
  rcases h b1 o1 b2 o2 rfl rfl with hne | hle1 | hle2
  · simp [hne]
  · simp [hle1]
  · simp [hle2]

theorem beBytes_of_slice_eq {m m' : Mem} {b : BlockId} {o : Int64} {k v : Nat} {blk blk' : Block}
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hsz : blk'.size = blk.size)
    (hby : ∀ i, o.toInt.toNat ≤ i → i < o.toInt.toNat + k → blk'.bytes i = blk.bytes i)
    (hbe : BeBytes m (.ptr b o) k v) :
    BeBytes m' (.ptr b o) k v := by
  obtain ⟨b', o', bs, hp, hrb, hlen, hfold⟩ := hbe
  cases hp
  refine ⟨b, o, bs, rfl, ?_, hlen, hfold⟩
  rw [readBytes_of_slice_eq hb hb' hsz hby]; exact hrb

theorem applyBinary_ptr_add_i32 {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Int64} {blk : Block}
    {el : CTy} {bv : BitVec 32}
    (hb : m.blocks b = some blk) (hsz1 : sizeofTy tags el = 1)
    (hlo : 0 ≤ o.toInt + bv.toInt) (hhi : o.toInt + bv.toInt ≤ (blk.size : Int)) :
    applyBinary strict tags m .add (.ptr b o) (.ptr el) (.int .i32 bv) (.int .i32) =
      some (.ptr b (Int64.ofInt (o.toInt + bv.toInt)), .ptr el) := by
  unfold applyBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_false, ↓reduceIte, valAsInt?, IntKind.signed, IntKind.bits]
  rw [evalPtrAdd_byte hb hsz1 hlo hhi]; rfl

theorem applyBinary_ptr_gt {tags : TypeEnv} {m : Mem} {b : BlockId} {o1 o2 : Int64} {blk : Block} {el : CTy}
    (hb : m.blocks b = some blk)
    (h1lo : 0 ≤ o1.toInt) (h1hi : o1.toInt ≤ (blk.size : Int))
    (h2lo : 0 ≤ o2.toInt) (h2hi : o2.toInt ≤ (blk.size : Int)) :
    applyBinary strict tags m .gt (.ptr b o1) (.ptr el) (.ptr b o2) (.ptr el) =
      some (.int .i32 (if o1.toInt > o2.toInt then 1 else 0), .int .i32) := by
  unfold applyBinary evalPtrCmp cmpOrd
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, beq_self_eq_true, guard_true, hb, bind, Option.bind, pure, Pure.pure]
  have hgd : (decide (0 ≤ o1.toInt) && decide (o1.toInt ≤ (blk.size : Int)) &&
      decide (0 ≤ o2.toInt) && decide (o2.toInt ≤ (blk.size : Int))) = true := by
    rw [decide_eq_true h1lo, decide_eq_true h1hi, decide_eq_true h2lo, decide_eq_true h2hi]; rfl
  rw [hgd]; simp only [guard_true, Option.map_some]
  by_cases h : o1.toInt > o2.toInt <;> simp [h]

theorem applyBinary_i32_lt {tags : TypeEnv} {m : Mem} (a b : BitVec 32) :
    applyBinary strict tags m .lt (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) =
      some (.int .i32 (if a.toInt < b.toInt then 1 else 0), .int .i32) := by
  have h1 : applyBinary strict tags m .lt (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) =
      evalIntBinary .lt (.int .i32 a) (.int .i32 b) := by
    simp only [applyBinary, CTy.isPtr, CTy.unqual, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [h1]
  have h2 : evalIntBinary .lt (.int .i32 a) (.int .i32 b) =
      some (.int .i32 (if decide ((BitVec.ofInt 32 a.toInt).toInt < (BitVec.ofInt 32 b.toInt).toInt) = true then 1 else 0), .int .i32) := rfl
  rw [h2, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  by_cases h : a.toInt < b.toInt <;> simp [h]

theorem int64_add_i32_toInt {o : Int64} {len : BitVec 32} {sz : Nat}
    (hlo : 0 ≤ o.toInt) (hlenLo : 0 ≤ len.toInt) (hhi : o.toInt + len.toInt ≤ (sz : Int))
    (hsz : sz < ptrDiffLimit) :
    (Int64.ofInt (o.toInt + len.toInt)).toInt = o.toInt + len.toInt := by
  have heq : o.toInt + len.toInt = ((o.toInt.toNat + len.toInt.toNat : Nat) : Int) := by omega
  rw [heq, int64_ofNat_toInt (by omega)]

/-! ## 3. `AMF_EncodeString` (Continuation-Polymorphic + Linked) -/

theorem wpt_call_EncodeString {prog : Prog} {env : Env} {m0 : Mem} {os0 : OSState}
    {s : RunState} {env0 : Env} {blks0 : List BlockId} {m : Mem} {os : OSState}
    {fs : List ExprFrame} {rctx : ExprCtx} {k0 : Cont} {fnTy : CTy}
    {b bBv : BlockId} {o1 o2 oBv : Int64} {blk blkBv : Block} {len : BitVec 32}
    {argVals : List (Val × CTy)} {Φ : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hd : stepDet prog strict s = some (.callFn "AMF_EncodeString" fnTy argVals fs rctx env0 blks0 m os k0))
    (hco : coerceInternalArgs m fnTy amfTU_fn_AMF_EncodeString argVals =
      some [.ptr b o1, .ptr b o2, .ptr bBv oBv])
    (hb : m.blocks b = some blk) (hperm : blk.perm = .rw)
    (ho1lo : 0 ≤ o1.toInt) (ho1hi : o1.toInt ≤ (blk.size : Int))
    (ho2lo : 0 ≤ o2.toInt) (ho2hi : o2.toInt ≤ (blk.size : Int))
    (hbBv : m.blocks bBv = some blkBv)
    (hinBv : Mem.inBounds blkBv oBv 16 = true)
    (hrdLen : Sem.readVal baseTags m bBv (Int64.ofInt (oBv.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 len))
    (hlenLo : 0 ≤ len.toInt)
    (hcap : o1.toInt + 5 + len.toInt ≤ (blk.size : Int) ∨
      (len.toInt < 65536 ∧ o1.toInt + 3 + len.toInt ≤ (blk.size : Int) ∧ o2.toInt < o1.toInt + 3 + len.toInt))
    (hwritePre : o1.toInt + 5 + len.toInt ≤ o2.toInt →
      let hdr : Nat := if len.toInt < 65536 then 3 else 5
      AmfDisjRange (.ptr b o1) (hdr + len.toInt.toNat) (.ptr bBv oBv) 16 ∧
      ∃ bs os_ blkS,
        Sem.readVal baseTags m bBv oBv (.ptr (.int .i8)) = some (.ptr bs os_) ∧
        m.blocks bs = some blkS ∧ Mem.inBounds blkS os_ len.toInt.toNat = true ∧
        AmfDisjRange (.ptr b o1) (hdr + len.toInt.toNat) (.ptr bs os_) len.toInt.toNat)
    (hkFail : o2.toInt < o1.toInt + 5 + len.toInt →
      ∀ m', m.nextBlock ≤ m'.nextBlock → (∀ x, (m.blocks x).isSome → m'.blocks x = m.blocks x) →
        WPTermSep prog strict memExt (.running (.expr (.ret (.rval .null (.ptr (.int .i8))) fs) rctx []) env0 blks0 m' os k0) Φ)
    (hkOk : o1.toInt + 5 + len.toInt ≤ o2.toInt →
      ∀ m' blk' bs os_ raw,
        m.nextBlock ≤ m'.nextBlock →
        m'.blocks b = some blk' → blk'.size = blk.size → blk'.perm = .rw → blk'.align = blk.align →
        blk'.baseAddr = blk.baseAddr →
        (∀ x, (m.blocks x).isSome → x ≠ b → m'.blocks x = m.blocks x) →
        (∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + (if len.toInt < 65536 then 3 else 5) + len.toInt.toNat ≤ i → blk'.bytes i = blk.bytes i) →
        m'.readBytes b o1 1 = some [.byte (if len.toInt < 65536 then 2 else 12)] →
        BeBytes m' (.ptr b (Int64.ofInt (o1.toInt + 1))) ((if len.toInt < 65536 then 3 else 5) - 1) len.toInt.toNat →
        Sem.readVal baseTags m bBv oBv (.ptr (.int .i8)) = some (.ptr bs os_) →
        m.readBytes bs os_ len.toInt.toNat = some raw →
        m'.readBytes b (Int64.ofInt (o1.toInt + (if len.toInt < 65536 then 3 else 5))) len.toInt.toNat = some raw →
        WPTermSep prog strict memExt
          (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o1.toInt + (if len.toInt < 65536 then 3 else 5) + len.toInt))) (.ptr (.int .i8))) fs) rctx [])
            env0 blks0 m' os k0) Φ) :
    WPTermSep prog strict memExt s Φ := by
  have htags := hInit.1
  have hgenv := hInit.2.1
  have hfns := hInit.2.2.1
  have hprotos := hInit.2.2.2.1
  have hstat := hInit.2.2.2.2.1
  have hno := hInit.2.2.2.2.2.2.1
  refine wpt_call_internal (fn := amfTU_fn_AMF_EncodeString) hd (hfns ▸ fn_AMF_EncodeString) hco
    (pushCallParams_ptr3_exists (Or.inr ⟨b, o1, rfl⟩) (Or.inr ⟨b, o2, rfl⟩) (Or.inr ⟨bBv, oBv, rfl⟩))
    fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bOut, m2, hbOut, hnb2, hrdOut, hblkOut2, hne2, hpush1⟩ :=
    pushCallParams_ptr_step_rw (el := .int .i8) (Or.inr ⟨b, o1, rfl⟩) hpush
  obtain ⟨bEnd, m3, hbEnd, hnb3, hrdEnd, hne3, hpush2⟩ :=
    pushCallParams_ptr_step (el := .int .i8) (Or.inr ⟨b, o2, rfl⟩) hpush1
  obtain ⟨bBvP, m4, hbBvP, hnb4, hrdBvP, hne4, hpush3⟩ :=
    pushCallParams_ptr_step (el := .const_ avalTy) (Or.inr ⟨bBv, oBv, rfl⟩) hpush2
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m4 = m1 := by simpa [pushCallParams] using hpush3
  have hne12 : bOut ≠ bEnd := by rw [hbOut, hbEnd, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne13 : bOut ≠ bBvP := by rw [hbOut, hbBvP, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne23 : bEnd ≠ bBvP := by rw [hbEnd, hbBvP, hnb3]; exact Nat.ne_of_lt (by omega)
  have hltB := C99.Proof.lt_nextBlock_of_some hb
  have hltBv := C99.Proof.lt_nextBlock_of_some hbBv
  have hneB : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bBvP :=
    ⟨by rw [hbOut]; exact Nat.ne_of_lt hltB,
     by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltB 1,
     by rw [hbBvP, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltB 2⟩
  have hneBv : bBv ≠ bOut ∧ bBv ≠ bEnd ∧ bBv ≠ bBvP :=
    ⟨by rw [hbOut]; exact Nat.ne_of_lt hltBv,
     by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltBv 1,
     by rw [hbBvP, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltBv 2⟩
  have hm4Eq : ∀ x, (m.blocks x).isSome → m4.blocks x = m.blocks x := fun x hx => by
    have hlt : x < m.nextBlock := by
      cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
    exact (hne4 _ (by rw [hbBvP, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2)).trans
      ((hne3 _ (by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1)).trans
        (hne2 _ (by rw [hbOut]; exact Nat.ne_of_lt hlt)))
  have hb4 : m4.blocks b = some blk := (hm4Eq b (by rw [hb]; rfl)).trans hb
  have hrdOut4 : Sem.readVal prog.tags m4 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
    rw [readVal_of_block_eq' (hne4 _ hne13), readVal_of_block_eq' (hne3 _ hne12)]; exact hrdOut
  have hrdEnd4 : Sem.readVal prog.tags m4 bEnd 0 (.ptr (.int .i8)) = some (.ptr b o2) := by
    rw [readVal_of_block_eq' (hne4 _ hne23)]; exact hrdEnd
  have hrdLen4 : Sem.readVal prog.tags m4 bBv (Int64.ofInt (oBv.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 len) := by
    rw [htags, readVal_of_block_eq' (hm4Eq bBv (by rw [hbBv]; rfl))]; exact hrdLen
  have hflLen : fieldLayout? prog.tags (.const_ avalTy) "av_len" = some (8, .int .i32) := by
    rw [htags]; cbv
  have hflVal : fieldLayout? prog.tags (.const_ avalTy) "av_val" = some (0, .ptr (.int .i8)) := by
    rw [htags]; cbv
  have hszI8 : sizeofTy prog.tags (.int .i8) = 1 := by unfold sizeofTy sizeofAux; rfl
  let afterGuardK : Cont :=
    .stmts [
      .ifStmt (.binary .lt (.arrow (.var "bv") "av_len") (.lit 65536 .i32 .none .dec none))
        (.block [
          .expr (.assign .eq (.deref (.incDec .postInc (.var "output"))) (.var "AMF_STRING")),
          .expr (.assign .eq (.var "output") (.call (.var "AMF_EncodeInt16") [.var "output", .var "outend", .arrow (.var "bv") "av_len"]))])
        (some (.block [
          .expr (.assign .eq (.deref (.incDec .postInc (.var "output"))) (.var "AMF_LONG_STRING")),
          .expr (.assign .eq (.var "output") (.call (.var "AMF_EncodeInt32") [.var "output", .var "outend", .arrow (.var "bv") "av_len"]))])),
      .expr (.call (.var "memcpy") [.var "output", .arrow (.var "bv") "av_val", .arrow (.var "bv") "av_len"]),
      .expr (.assign .addEq (.var "output") (.arrow (.var "bv") "av_len")),
      .returnStmt (some (.var "output"))]
      (.blockEnd (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
        (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)) [bBvP, bEnd, bOut]
        (.callFrame env0 blks0 (.ptr (.int .i8)) amfTU_fn_AMF_EncodeString.body fs rctx k0))
  have hRetNull : o2.toInt < o1.toInt + 5 + len.toInt →
      WPTermSep prog strict memExt
        (.running (.stmt (.returnStmt (some (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none))))))
          (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
            (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)) [] m4 os afterGuardK) Φ := by
    intro hlt
    refine WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_cast (cv := .null) (by simp [castVal, ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
    refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inl rfl)) ?_
    refine hkFail hlt _ (by simp only [Props.freeStack_nextBlock, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) (fun x hx => ?_)
    have hltX : x < m.nextBlock := by
      cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
    have hneX : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bBvP :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hltX,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltX 1,
       by rw [hbBvP, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltX 2⟩
    rw [freeStack_blocks_of_not_mem (by simp [hneX.1, hneX.2.1, hneX.2.2]),
      freeStack_blocks_of_not_mem (by simp), hm4Eq x hx]
  -- Helper for evaluating `output + 1 + 4 + bv->av_len > outend` (requires `o1 + 5 + len ≤ blk.size`)
  have hEvalRhs : o1.toInt + 5 + len.toInt ≤ (blk.size : Int) →
      ∀ (hkRhs : WPTermSep prog strict memExt
        (.running (.expr (.ret (.rval (.int .i32 (if o1.toInt + 5 + len.toInt > o2.toInt then 1 else 0)) (.int .i32)) [.logOrEndF])
          (.branch (.returnStmt (some (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none))))) .nop) [])
          (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
            (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)) [] m4 os afterGuardK) Φ),
      WPTermSep prog strict memExt
        (.running (.expr (.eval .rval
          (.binary .gt (.binary .add (.binary .add (.binary .add (.var "output") (.lit 1 .i32 .none .dec none))
            (.lit 4 .i32 .none .dec none)) (.arrow (.var "bv") "av_len")) (.var "outend")) [.logOrEndF])
          (.branch (.returnStmt (some (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none))))) .nop) [])
          (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
            (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)) [] m4 os afterGuardK) Φ := by
    intro hcap5 hkRhs
    have h1_64 : (Int64.ofInt (o1.toInt + 1)).toInt = o1.toInt + 1 := int64_add_nat_toInt (k := 1) ho1lo (by omega) blk.sizeLt
    have h5_64 : (Int64.ofInt (o1.toInt + 5)).toInt = o1.toInt + 5 := int64_add_nat_toInt (k := 5) ho1lo (by omega) blk.sizeLt
    have h5l_64 : (Int64.ofInt (o1.toInt + 5 + len.toInt)).toInt = o1.toInt + 5 + len.toInt := by
      have : o1.toInt + 5 + len.toInt = ((o1.toInt.toNat + 5 + len.toInt.toNat : Nat) : Int) := by omega
      rw [this, int64_ofNat_toInt (by have := blk.sizeLt; omega)]
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut4 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    have ha1 : applyBinary strict prog.tags m4 .add (.ptr b o1) (.ptr (.int .i8)) (ofIntCast .i32 1) (.int .i32) =
        some (.ptr b (Int64.ofInt (o1.toInt + 1)), .ptr (.int .i8)) := by
      have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
      have h := applyBinary_ptr_add_i32 (tags := prog.tags) (o := o1) (el := .int .i8) (bv := BitVec.ofInt 32 1) hb4 hszI8
        (by rw [h1]; omega) (by rw [h1]; omega)
      rw [h1] at h; exact h
    refine wpt_bin ha1 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    have ha4 : applyBinary strict prog.tags m4 .add (.ptr b (Int64.ofInt (o1.toInt + 1))) (.ptr (.int .i8))
        (ofIntCast .i32 4) (.int .i32) = some (.ptr b (Int64.ofInt (o1.toInt + 5)), .ptr (.int .i8)) := by
      have h4 : (BitVec.ofInt 32 4).toInt = 4 := by decide
      have h := applyBinary_ptr_add_i32 (el := .int .i8) (bv := BitVec.ofInt 32 4) hb4 hszI8
        (o := Int64.ofInt (o1.toInt + 1)) (by rw [h1_64, h4]; omega) (by rw [h1_64, h4]; omega)
      rw [h1_64, h4, show o1.toInt + 1 + 4 = o1.toInt + 5 by omega] at h
      exact h
    refine wpt_bin ha4 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdBvP ?_
    refine wpt_arrow_rval rfl hflLen trivial rfl hrdLen4 ?_
    have haL : applyBinary strict prog.tags m4 .add (.ptr b (Int64.ofInt (o1.toInt + 5))) (.ptr (.int .i8))
        (.int .i32 len) (.int .i32) = some (.ptr b (Int64.ofInt (o1.toInt + 5 + len.toInt)), .ptr (.int .i8)) := by
      have h := applyBinary_ptr_add_i32 (el := .int .i8) (bv := len) hb4 hszI8
        (o := Int64.ofInt (o1.toInt + 5)) (by rw [h5_64]; omega) (by rw [h5_64]; omega)
      rwa [h5_64] at h
    refine wpt_bin haL ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdEnd4 ?_
    have hgt5 : applyBinary strict prog.tags m4 .gt (.ptr b (Int64.ofInt (o1.toInt + 5 + len.toInt))) (.ptr (.int .i8))
        (.ptr b o2) (.ptr (.int .i8)) =
        some (.int .i32 (if o1.toInt + 5 + len.toInt > o2.toInt then 1 else 0), .int .i32) := by
      have h := applyBinary_ptr_gt (tags := prog.tags) (el := .int .i8) hb4 (o1 := Int64.ofInt (o1.toInt + 5 + len.toInt)) (o2 := o2)
        (by rw [h5l_64]; omega) (by rw [h5l_64]; omega) ho2lo ho2hi
      rwa [h5l_64] at h
    refine wpt_bin hgt5 hkRhs
  -- Helper for the main encoding body (after line 518 guard passes, i.e., `o1 + 5 + len ≤ o2`)
  have hBody : o1.toInt + 5 + len.toInt ≤ o2.toInt →
      WPTermSep prog strict memExt
        (.running (.stmt .nop)
          (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
            (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)) [] m4 os
          (.stmts [
            .ifStmt (.binary .lt (.arrow (.var "bv") "av_len") (.lit 65536 .i32 .none .dec none))
              (.block [
                .expr (.assign .eq (.deref (.incDec .postInc (.var "output"))) (.var "AMF_STRING")),
                .expr (.assign .eq (.var "output") (.call (.var "AMF_EncodeInt16") [.var "output", .var "outend", .arrow (.var "bv") "av_len"]))])
              (some (.block [
                .expr (.assign .eq (.deref (.incDec .postInc (.var "output"))) (.var "AMF_LONG_STRING")),
                .expr (.assign .eq (.var "output") (.call (.var "AMF_EncodeInt32") [.var "output", .var "outend", .arrow (.var "bv") "av_len"]))])),
            .expr (.call (.var "memcpy") [.var "output", .arrow (.var "bv") "av_val", .arrow (.var "bv") "av_len"]),
            .expr (.assign .addEq (.var "output") (.arrow (.var "bv") "av_len")),
            .returnStmt (some (.var "output"))]
            (.blockEnd (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
              (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)) [bBvP, bEnd, bOut]
              (.callFrame env0 blks0 (.ptr (.int .i8)) amfTU_fn_AMF_EncodeString.body fs rctx k0)))) Φ := by
    intro hroom
    obtain ⟨hdisjBv, bs, os_, blkS, hrdVal, hbs, hinS, hdisjS⟩ := hwritePre hroom
    let hdr : Nat := if len.toInt < 65536 then 3 else 5
    have hhdr_ge3 : 3 ≤ hdr := by dsimp only [hdr]; split <;> omega
    have hhdr_le5 : hdr ≤ 5 := by dsimp only [hdr]; split <;> omega
    have hhdrCast : (hdr : Int) = if len.toInt < 65536 then 3 else 5 := by dsimp only [hdr]; split <;> rfl
    have hltS := C99.Proof.lt_nextBlock_of_some hbs
    have hneS : bs ≠ bOut ∧ bs ≠ bEnd ∧ bs ≠ bBvP :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hltS,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltS 1,
       by rw [hbBvP, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltS 2⟩
    obtain ⟨raw, hraw⟩ : ∃ raw, m.readBytes bs os_ len.toInt.toNat = some raw := by
      unfold Mem.readBytes; simp only [hbs, hinS, guard_true, bind, Option.bind, pure, Pure.pure]; exact ⟨_, rfl⟩
    obtain ⟨blkO2, hbo2, hszO, hpO, halO⟩ := hblkOut2
    have hbo4 : m4.blocks bOut = some blkO2 := (hne4 _ hne13).trans ((hne3 _ hne12).trans hbo2)
    have h1_64 : (Int64.ofInt (o1.toInt + 1)).toInt = o1.toInt + 1 := int64_add_nat_toInt (k := 1) ho1lo (by omega) blk.sizeLt
    have hhdr_64 : (Int64.ofInt (o1.toInt + hdr)).toInt = o1.toInt + hdr :=
      int64_add_nat_toInt (k := hdr) ho1lo (by omega) blk.sizeLt
    have hhdrL_64 : (Int64.ofInt (o1.toInt + hdr + len.toInt)).toInt = o1.toInt + hdr + len.toInt := by
      have : o1.toInt + hdr + len.toInt = ((o1.toInt.toNat + hdr + len.toInt.toNat : Nat) : Int) := by omega
      rw [this, int64_ofNat_toInt (by have := blk.sizeLt; omega)]
    -- Continuation after the `if (bv->av_len < 65536) { ... } else { ... }` block:
    -- we have written the `hdr`-byte header at `[o1, o1 + hdr)` and updated `bOut` to `.ptr b (o1 + hdr)`.
    have hAfterHdr : ∀ (mH : Mem) (blkH blkOH : Block),
        m4.nextBlock ≤ mH.nextBlock →
        mH.blocks b = some blkH → blkH.size = blk.size → blkH.perm = .rw → blkH.align = blk.align →
        blkH.baseAddr = blk.baseAddr →
        mH.blocks bOut = some blkOH → blkOH.size = 8 → blkOH.perm = .rw → blkOH.align = 8 →
        Sem.readVal prog.tags mH bOut 0 (.ptr (.int .i8)) = some (.ptr b (Int64.ofInt (o1.toInt + hdr))) →
        Sem.readVal prog.tags mH bBvP 0 (.ptr (.const_ avalTy)) = some (.ptr bBv oBv) →
        (∀ x, (m.blocks x).isSome → x ≠ b → mH.blocks x = m.blocks x) →
        (∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + hdr ≤ i → blkH.bytes i = blk.bytes i) →
        mH.readBytes b o1 1 = some [.byte (if len.toInt < 65536 then 2 else 12)] →
        BeBytes mH (.ptr b (Int64.ofInt (o1.toInt + 1))) (hdr - 1) len.toInt.toNat →
        WPTermSep prog strict memExt
          (.running (.stmt .nop)
            (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
              (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)) [] mH os
            (.stmts [
              .expr (.call (.var "memcpy") [.var "output", .arrow (.var "bv") "av_val", .arrow (.var "bv") "av_len"]),
              .expr (.assign .addEq (.var "output") (.arrow (.var "bv") "av_len")),
              .returnStmt (some (.var "output"))]
              (.blockEnd (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
                (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)) [bBvP, bEnd, bOut]
                (.callFrame env0 blks0 (.ptr (.int .i8)) amfTU_fn_AMF_EncodeString.body fs rctx k0)))) Φ := by
      intro mH blkH blkOH hnbH hbH hszH hpH halH hbaH hboH hszOH hpOH halOH hrdOH hrdBvH hneH hbyH htagH hbeH
      have hdisjBvH : AmfDisjRange (.ptr b o1) hdr (.ptr bBv oBv) 16 :=
        disjRange_sub hdisjBv (Int.le_refl _) (by omega)
      obtain ⟨hrdValH, hrdLenH⟩ :=
        readAVal_pres_of_disj hb hbH hszH hbaH hneH hbyH hbBv hinBv hdisjBvH ho1lo
      rw [hrdVal] at hrdValH; rw [hrdLen] at hrdLenH
      have hluMemcpy : (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
          (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)).lookup "memcpy" = none := by
        rw [hstat, List.nil_append, hgenv]
        have h1 : ("memcpy" == "bv") = false := by decide
        have h2 : ("memcpy" == "outend") = false := by decide
        have h3 : ("memcpy" == "output") = false := by decide
        simp only [List.lookup, h1, h2, h3]; exact hno "memcpy" (by decide)
      have henumMemcpy : enumConst? prog.tags "memcpy" = none := by rw [htags]; cbv
      have hprMemcpy : prog.fnProtos "memcpy" =
          some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)], false) :=
        hprotos ▸ proto_memcpy
      -- `memcpy(output, bv->av_val, bv->av_len);`
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
      refine wpt_var_fn hluMemcpy henumMemcpy hprMemcpy ?_
      refine WPTermSep.of_exprPure rfl ?_
      refine wpt_var_rval (by rfl) trivial rfl hrdOH ?_
      refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
      refine wpt_var_rval (by rfl) trivial rfl hrdBvH ?_
      refine wpt_arrow_rval rfl hflVal trivial rfl (by rw [Props.int64_ofInt_add_zero, htags]; exact hrdValH) ?_
      refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
      refine wpt_var_rval (by rfl) trivial rfl hrdBvH ?_
      refine wpt_arrow_rval rfl hflLen trivial rfl (by rw [htags]; exact hrdLenH) ?_
      have hcoMc : coerceCallArgs mH [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false
          [(.ptr b (Int64.ofInt (o1.toInt + hdr)), .ptr (.int .i8)), (.ptr bs os_, .ptr (.int .i8)), (.int .i32 len, .int .i32)] =
          some [.ptr b (Int64.ofInt (o1.toInt + hdr)), .ptr bs os_, .int .u64 (BitVec.ofNat 64 len.toInt.toNat)] := by
        simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length, beq_self_eq_true, guard_true,
          List.zip, List.zipWith, List.mapM, List.mapM.loop, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
          ofIntCast, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux]
        congr 3
        have hlenEq : len.toInt = (len.toInt.toNat : Int) := by omega
        rw [hlenEq, BitVec.ofInt_natCast, Int.toNat_natCast]
      have hdisjMc : Libc.ptrDisjointOrEq b (Int64.ofInt (o1.toInt + hdr)) bs os_ len.toInt.toNat = true := by
        refine ptrDisjointOrEq_of_disjRange (disjRange_sub hdisjS (by rw [hhdr_64]; omega) (by rw [hhdr_64]; omega))
      have hinDH : Mem.inBounds blkH (Int64.ofInt (o1.toInt + hdr)) len.toInt.toNat = true := by
        rw [inBounds_iff, hhdr_64, hszH]; omega
      have hloS : 0 ≤ os_.toInt := (inBounds_iff.mp hinS).1
      have hrawH : mH.readBytes bs os_ len.toInt.toNat = some raw := by
        rw [readBytes_pres_of_disj hb hbH hszH hneH hbyH (disjRange_sub hdisjS (Int.le_refl _) (by omega))
          ho1lo hloS (by rw [hbs]; rfl)]
        exact hraw
      have hbsH : ∃ blkSH, mH.blocks bs = some blkSH := by
        by_cases hsb : bs = b
        · subst hsb; exact ⟨blkH, hbH⟩
        · exact ⟨blkS, (hneH bs (by rw [hbs]; rfl) hsb).trans hbs⟩
      obtain ⟨blkSH, hbsH⟩ := hbsH
      refine wpt_call_memcpy rfl (hfns ▸ fn_memcpy_none) rfl hcoMc hdisjMc hbH hpH hinDH hbsH hrawH ?_
      intro mM blkM hwrM hbM hszM hpM halM hbaM hnbM hneM hbyM hrawM
      refine wpt_discard ?_
      -- `output += bv->av_len;`
      have hboM : mM.blocks bOut = some blkOH := (hneM _ hneB.1.symm).trans hboH
      have hrdOM : Sem.readVal prog.tags mM bOut 0 (.ptr (.int .i8)) = some (.ptr b (Int64.ofInt (o1.toInt + hdr))) := by
        rw [readVal_of_block_eq' (hneM _ hneB.1.symm)]; exact hrdOH
      have hrdBvM : Sem.readVal prog.tags mM bBvP 0 (.ptr (.const_ avalTy)) = some (.ptr bBv oBv) := by
        rw [readVal_of_block_eq' (hneM _ hneB.2.2.symm)]; exact hrdBvH
      have hbyMH : ∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + hdr + len.toInt.toNat ≤ i → blkM.bytes i = blk.bytes i := by
        intro i hi
        have h1 : blkM.bytes i = blkH.bytes i := hbyM i (by rw [hhdr_64]; omega)
        have h2 : blkH.bytes i = blk.bytes i := hbyH i (by omega)
        exact h1.trans h2
      have hneMH : ∀ x, (m.blocks x).isSome → x ≠ b → mM.blocks x = m.blocks x :=
        fun x hx hxb => (hneM x hxb).trans (hneH x hx hxb)
      have hdisjBvM : AmfDisjRange (.ptr b o1) (hdr + len.toInt.toNat) (.ptr bBv oBv) 16 := hdisjBv
      obtain ⟨_, hrdLenM⟩ :=
        readAVal_pres_of_disj hb hbM (hszM.trans hszH) (hbaM.trans hbaH) hneMH
          (fun i hi => hbyMH i (by omega)) hbBv hinBv hdisjBvM ho1lo
      rw [hrdLen] at hrdLenM
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
      refine wpt_var_lval (by rfl) ?_
      refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
      refine wpt_var_rval (by rfl) trivial rfl hrdBvM ?_
      refine wpt_arrow_rval rfl hflLen trivial rfl (by rw [htags]; exact hrdLenM) ?_
      have haddOut : applyBinary strict prog.tags mM .add (.ptr b (Int64.ofInt (o1.toInt + hdr))) (.ptr (.int .i8))
          (.int .i32 len) (.int .i32) = some (.ptr b (Int64.ofInt (o1.toInt + hdr + len.toInt)), .ptr (.int .i8)) := by
        have h := applyBinary_ptr_add_i32 (el := .int .i8) (bv := len) hbM hszI8
          (o := Int64.ofInt (o1.toInt + hdr)) (by rw [hhdr_64]; omega) (by rw [hhdr_64, hszM, hszH]; omega)
        rwa [hhdr_64] at h
      obtain ⟨mF, blkOF, hwrOF, hrdOF, _, _, _, _, hnbF, hneF⟩ :=
        writeVal_stack_ptr_update (tags := prog.tags) (el := .int .i8) hboM hpOH hszOH halOH
          (Or.inr ⟨b, Int64.ofInt (o1.toInt + hdr + len.toInt), rfl⟩)
      refine wpt_assign_bin_scalar rfl rfl hrdOM haddOut (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) hwrOF ?_
      refine wpt_discard ?_
      -- `return output;`
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)
      refine wpt_var_rval (by rfl) trivial rfl hrdOF ?_
      refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ?_
      rw [hhdrCast]
      -- Postcondition & frame after `freeStack`
      have hltB_mH : b < m4.nextBlock := Nat.lt_of_lt_of_le hltB (by rw [hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_le_add_nat _ _)
      have hbmF : ((mF.freeStack []).freeStack [bBvP, bEnd, bOut]).blocks b = some blkM := by
        rw [freeStack_blocks_of_not_mem (by simp [hneB.1, hneB.2.1, hneB.2.2]),
          freeStack_blocks_of_not_mem (by simp), hneF _ hneB.1]; exact hbM
      have htagM : mM.readBytes b o1 1 = some [.byte (if len.toInt < 65536 then 2 else 12)] := by
        rw [readBytes_of_slice_eq hbH hbM hszM fun i hi1 hi2 => hbyM i (by rw [hhdr_64]; omega)]
        exact htagH
      have hbeM : BeBytes mM (.ptr b (Int64.ofInt (o1.toInt + 1))) (hdr - 1) len.toInt.toNat :=
        beBytes_of_slice_eq hbH hbM hszM (fun i hi1 hi2 => hbyM i (by rw [h1_64, hhdr_64] at *; omega)) hbeH
      have htagF : ((mF.freeStack []).freeStack [bBvP, bEnd, bOut]).readBytes b o1 1 =
          some [.byte (if len.toInt < 65536 then 2 else 12)] := by
        unfold Mem.readBytes at htagM ⊢; rw [hbM] at htagM; rw [hbmF]; exact htagM
      have hbeF : BeBytes ((mF.freeStack []).freeStack [bBvP, bEnd, bOut]) (.ptr b (Int64.ofInt (o1.toInt + 1))) (hdr - 1) len.toInt.toNat :=
        beBytes_of_slice_eq hbM hbmF rfl (fun _ _ _ => rfl) hbeM
      have hrawF : ((mF.freeStack []).freeStack [bBvP, bEnd, bOut]).readBytes b (Int64.ofInt (o1.toInt + hdr)) len.toInt.toNat = some raw := by
        unfold Mem.readBytes at hrawM ⊢; rw [hbM] at hrawM; rw [hbmF]; exact hrawM
      refine hkOk hroom _ blkM bs os_ raw
        (by simp only [Props.freeStack_nextBlock, hnbF, hnbM]
            exact Nat.le_trans (by rw [hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_le_add_nat _ _) hnbH)
        hbmF (hszM.trans hszH) hpM (halM.trans halH) (hbaM.trans hbaH)
        (fun x hx hxb => by
          have hltX : x < m.nextBlock := by
            cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
          have hneX : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bBvP :=
            ⟨by rw [hbOut]; exact Nat.ne_of_lt hltX,
             by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltX 1,
             by rw [hbBvP, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltX 2⟩
          rw [freeStack_blocks_of_not_mem (by simp [hneX.1, hneX.2.1, hneX.2.2]),
            freeStack_blocks_of_not_mem (by simp), hneF x hneX.1, hneMH x hx hxb])
        hbyMH htagF hbeF hrdVal hraw (by rwa [hhdrCast] at hrawF)
    -- Now step through `if (bv->av_len < 65536)`!
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdBvP ?_
    refine wpt_arrow_rval rfl hflLen trivial rfl hrdLen4 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    have hlt65 : applyBinary strict prog.tags m4 .lt (.int .i32 len) (.int .i32) (ofIntCast .i32 65536) (.int .i32) =
        some (.int .i32 (if len.toInt < 65536 then 1 else 0), .int .i32) := by
      have h := applyBinary_i32_lt (tags := prog.tags) (m := m4) len (BitVec.ofInt 32 65536)
      rw [show (BitVec.ofInt 32 65536).toInt = 65536 by decide] at h; exact h
    refine wpt_bin hlt65 ?_
    -- Common `*output++ = tag` step helper for both branches
    have hadd1 : applyBinary strict prog.tags m4 .add (.ptr b o1) (.ptr (.int .i8)) (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
        some (.ptr b (Int64.ofInt (o1.toInt + 1)), .ptr (.int .i8)) := by
      have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
      simpa [h1] using
        applyBinary_ptr_add_i32 (o := o1) (el := .int .i8) (bv := BitVec.ofInt 32 1) hb4 hszI8
          (by rw [h1]; omega) (by rw [h1]; omega)
    obtain ⟨m5, blkO5, hwrO5, hrdO5, hbo5, hszO5, hpO5, halO5, hnb5, hne5⟩ :=
      writeVal_stack_ptr_update (tags := prog.tags) (el := .int .i8) hbo4 hpO hszO halO (Or.inr ⟨b, Int64.ofInt (o1.toInt + 1), rfl⟩)
    have hb5 : m5.blocks b = some blk := (hne5 _ hneB.1).trans hb4
    have hconfB : ModSet.conflicts [⟨bOut, 0, sizeofTy prog.tags (.ptr (.int .i8))⟩] b o1 (sizeofTy prog.tags (.int .i8)) = false := by
      simp [ModSet.conflicts, beq_false_of_ne hneB.1.symm]
    by_cases hshort : len.toInt < 65536
    · -- Short string (`AMF_STRING = 2`, `AMF_EncodeInt16`)
      have hhdr3 : hdr = 3 := by simp [hdr, hshort]
      refine wpt_branch (by simp [hshort]; exact isTruthy_i32_one) ?_
      simp only [↓reduceIte]
      obtain ⟨m6, blk6, hwr6, _, hb6, hsz6, hp6, hal6, hba6, hby6, hnb6, hne6⟩ :=
        writeVal_i8_some (BitVec.ofInt 8 (BitVec.ofInt 32 2).toInt) hb5 hperm ho1lo (by omega)
      have hluStr : (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
          (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)).lookup "AMF_STRING" = none := by
        rw [hstat, List.nil_append, hgenv]
        have h1 : ("AMF_STRING" == "bv") = false := by decide
        have h2 : ("AMF_STRING" == "outend") = false := by decide
        have h3 : ("AMF_STRING" == "output") = false := by decide
        simp only [List.lookup, h1, h2, h3]; exact hno "AMF_STRING" (by decide)
      have henumStr : enumConst? prog.tags "AMF_STRING" = some 2 := by rw [htags]; exact enumConst_AMF_STRING
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
      refine wpt_var_lval (by rfl) ?_
      refine wpt_incDec rfl hrdOut4 hadd1 hwrO5 ?_
      refine wpt_deref_lval rfl ?_
      refine WPTermSep.of_exprPure rfl ?_
      refine wpt_var_enum hluStr henumStr ?_
      refine wpt_assign_scalar hconfB (castVal_i8_of_i32 _) hwr6 ?_
      refine wpt_discard ?_
      -- `output = AMF_EncodeInt16(output, outend, bv->av_len);`
      have hbo6 : m6.blocks bOut = some blkO5 := (hne6 _ hneB.1.symm).trans hbo5
      have hrdO6 : Sem.readVal prog.tags m6 bOut 0 (.ptr (.int .i8)) = some (.ptr b (Int64.ofInt (o1.toInt + 1))) := by
        rw [readVal_of_block_eq' (hne6 _ hneB.1.symm)]; exact hrdO5
      have hrdEnd6 : Sem.readVal prog.tags m6 bEnd 0 (.ptr (.int .i8)) = some (.ptr b o2) := by
        rw [readVal_of_block_eq' ((hne6 _ hneB.2.1.symm).trans (hne5 _ hne12.symm))]; exact hrdEnd4
      have hrdBv6 : Sem.readVal prog.tags m6 bBvP 0 (.ptr (.const_ avalTy)) = some (.ptr bBv oBv) := by
        rw [readVal_of_block_eq' ((hne6 _ hneB.2.2.symm).trans (hne5 _ hne13.symm))]; exact hrdBvP
      have hne6m : ∀ x, (m.blocks x).isSome → x ≠ b → m6.blocks x = m.blocks x := fun x hx hxb => by
        have hltX : x < m.nextBlock := by
          cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
        have hxOut : x ≠ bOut := by rw [hbOut]; exact Nat.ne_of_lt hltX
        exact (hne6 x hxb).trans ((hne5 x hxOut).trans (hm4Eq x hx))
      have hby6' : ∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + 1 ≤ i → blk6.bytes i = blk.bytes i := by
        intro i hi; rw [hby6 i]; split
        · exfalso; omega
        · rfl
      obtain ⟨_, hrdLen6⟩ :=
        readAVal_pres_of_disj hb hb6 hsz6 hba6 hne6m hby6' hbBv hinBv
          (disjRange_sub hdisjBv (Int.le_refl _) (by omega)) ho1lo
      rw [hrdLen] at hrdLen6
      have hlu16 : (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
          (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)).lookup "AMF_EncodeInt16" = none := by
        rw [hstat, List.nil_append, hgenv]
        have h1 : ("AMF_EncodeInt16" == "bv") = false := by decide
        have h2 : ("AMF_EncodeInt16" == "outend") = false := by decide
        have h3 : ("AMF_EncodeInt16" == "output") = false := by decide
        simp only [List.lookup, h1, h2, h3]; exact hno "AMF_EncodeInt16" (by decide)
      have henum16 : enumConst? prog.tags "AMF_EncodeInt16" = none := by rw [htags]; cbv
      have hpr16 : prog.fnProtos "AMF_EncodeInt16" =
          some (amfTU_fn_AMF_EncodeInt16.retTy, amfTU_fn_AMF_EncodeInt16.params.map (·.ty), false) :=
        hprotos ▸ proto_AMF_EncodeInt16
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
      refine wpt_var_lval (by rfl) ?_
      refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
      refine wpt_var_fn hlu16 henum16 hpr16 ?_
      refine WPTermSep.of_exprPure rfl ?_
      refine wpt_var_rval (by rfl) trivial rfl hrdO6 ?_
      refine WPTermSep.of_exprPure rfl ?_
      refine wpt_var_rval (by rfl) trivial rfl hrdEnd6 ?_
      refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
      refine wpt_var_rval (by rfl) trivial rfl hrdBv6 ?_
      refine wpt_arrow_rval rfl hflLen trivial rfl (by rw [htags]; exact hrdLen6) ?_
      have hco16 : coerceCallArgs m6 (amfTU_fn_AMF_EncodeInt16.params.map (·.ty)) false
          [(.ptr b (Int64.ofInt (o1.toInt + 1)), .ptr (.int .i8)), (.ptr b o2, .ptr (.int .i8)), (.int .i32 len, .int .i32)] =
          some [.ptr b (Int64.ofInt (o1.toInt + 1)), .ptr b o2, .int .i16 (BitVec.ofInt 16 len.toInt)] := by
        simp [amfTU_fn_AMF_EncodeInt16, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
          ofIntCast, IntKind.bits, IntKind.signed]
      refine wpt_call_EncodeInt16 (hfns ▸ fn_AMF_EncodeInt16) rfl hco16
        (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
        (Or.inr (Or.inr ⟨b, Int64.ofInt (o1.toInt + 1), o2, blk6, rfl, rfl, hb6, hp6,
          by rw [h1_64]; omega, by rw [h1_64, hsz6]; omega, ho2lo, by rw [hsz6]; exact ho2hi⟩))
        (fun hfail => by exfalso; have := hfail b (Int64.ofInt (o1.toInt + 1)) o2 rfl rfl; rw [h1_64] at this; omega)
        (fun b' o1' o2' blk' m7 blk7 hEq1 hEq2 hb6' _ _ _ _ hnb7 hb7 hsz7 hp7 hal7 hba7 hne7 hby7 hbe7 => ?_)
      cases hEq1; cases hEq2; rw [hb6] at hb6'; cases hb6'
      have h3_eq : Int64.ofInt ((Int64.ofInt (o1.toInt + 1)).toInt + 2) = Int64.ofInt (o1.toInt + hdr) := by
        rw [h1_64, hhdr3]; congr 1; omega
      rw [h3_eq]
      have hbo7 : m7.blocks bOut = some blkO5 := (hne7 _ (by rw [hbo6]; rfl) hneB.1.symm).trans hbo6
      obtain ⟨m8, blkO8, hwrO8, hrdO8, hbo8, hszO8, hpO8, halO8, hnb8, hne8⟩ :=
        writeVal_stack_ptr_update (tags := prog.tags) (el := .int .i8) hbo7 hpO5 hszO5 halO5
          (Or.inr ⟨b, Int64.ofInt (o1.toInt + hdr), rfl⟩)
      refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) hwrO8 ?_
      refine wpt_discard ?_
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)
      rw [freeStack_nil_eq]
      have hb8 : m8.blocks b = some blk7 := (hne8 _ hneB.1).trans hb7
      have hne8m : ∀ x, (m.blocks x).isSome → x ≠ b → m8.blocks x = m.blocks x := fun x hx hxb => by
        have hltX : x < m.nextBlock := by
          cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
        have hxOut : x ≠ bOut := by rw [hbOut]; exact Nat.ne_of_lt hltX
        have hlive6 : (m6.blocks x).isSome := by rw [hne6m x hx hxb]; exact hx
        exact (hne8 x hxOut).trans ((hne7 x hlive6 hxb).trans (hne6m x hx hxb))
      have hby8 : ∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + hdr ≤ i → blk7.bytes i = blk.bytes i := by
        intro i hi
        have h1 := hby7 i (by rw [h1_64, hhdr3] at *; omega)
        have h2 := hby6' i (by rw [hhdr3] at *; omega)
        exact h1.trans h2
      have htag8 : m8.readBytes b o1 1 = some [.byte (if len.toInt < 65536 then 2 else 12)] := by
        simp only [hshort, ↓reduceIte]
        have hin1 : Mem.inBounds blk7 o1 1 = true := by rw [inBounds_iff, hsz7, hsz6]; omega
        unfold Mem.readBytes
        simp only [hb8, hin1, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        change [blk7.bytes (o1.toInt.toNat + 0)] = [.byte 2]
        rw [Nat.add_zero, hby7 o1.toInt.toNat (by rw [h1_64]; omega), hby6 o1.toInt.toNat]
        simp
      have hlenNat16 : (BitVec.ofInt 16 len.toInt).toNat = len.toInt.toNat := by
        have hle : len.toInt = (len.toInt.toNat : Int) := by omega
        rw [hle, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have hbe8 : BeBytes m8 (.ptr b (Int64.ofInt (o1.toInt + 1))) (hdr - 1) len.toInt.toNat := by
        rw [hhdr3]; rw [hlenNat16] at hbe7
        exact beBytes_of_slice_eq hb7 hb8 rfl (fun _ _ _ => rfl) hbe7
      have hrdBv8 : Sem.readVal prog.tags m8 bBvP 0 (.ptr (.const_ avalTy)) = some (.ptr bBv oBv) := by
        have hbv6Live : (m6.blocks bBvP).isSome := by
          have : m6.blocks bBvP = m4.blocks bBvP := (hne6 _ hneB.2.2.symm).trans (hne5 _ hne13.symm)
          rw [this]; exact blocks_isSome_of_readVal hrdBvP
        rw [readVal_of_block_eq' ((hne8 _ hne13.symm).trans (hne7 _ hbv6Live hneB.2.2.symm))]
        exact hrdBv6
      exact hAfterHdr m8 blk7 blkO8 (by rw [hnb8]; exact Nat.le_trans (by rw [hnb6, hnb5]; exact Nat.le_refl _) hnb7)
        hb8 (hsz7.trans hsz6) hp7 (hal7.trans hal6) (hba7.trans hba6)
        hbo8 hszO8 hpO8 halO8 hrdO8 hrdBv8 hne8m hby8 htag8 hbe8
    · -- Long string (`AMF_LONG_STRING = 12`, `AMF_EncodeInt32`)
      have hhdr5 : hdr = 5 := by simp [hdr, hshort]
      refine wpt_branch (by simp [hshort]; exact isTruthy_i32_zero) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨m6, blk6, hwr6, _, hb6, hsz6, hp6, hal6, hba6, hby6, hnb6, hne6⟩ :=
        writeVal_i8_some (BitVec.ofInt 8 (BitVec.ofInt 32 12).toInt) hb5 hperm ho1lo (by omega)
      have hluLStr : (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
          (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)).lookup "AMF_LONG_STRING" = none := by
        rw [hstat, List.nil_append, hgenv]
        have h1 : ("AMF_LONG_STRING" == "bv") = false := by decide
        have h2 : ("AMF_LONG_STRING" == "outend") = false := by decide
        have h3 : ("AMF_LONG_STRING" == "output") = false := by decide
        simp only [List.lookup, h1, h2, h3]; exact hno "AMF_LONG_STRING" (by decide)
      have henumLStr : enumConst? prog.tags "AMF_LONG_STRING" = some 12 := by rw [htags]; exact enumConst_AMF_LONG_STRING
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
      refine wpt_var_lval (by rfl) ?_
      refine wpt_incDec rfl hrdOut4 hadd1 hwrO5 ?_
      refine wpt_deref_lval rfl ?_
      refine WPTermSep.of_exprPure rfl ?_
      refine wpt_var_enum hluLStr henumLStr ?_
      refine wpt_assign_scalar hconfB (castVal_i8_of_i32 _) hwr6 ?_
      refine wpt_discard ?_
      -- `output = AMF_EncodeInt32(output, outend, bv->av_len);`
      have hbo6 : m6.blocks bOut = some blkO5 := (hne6 _ hneB.1.symm).trans hbo5
      have hrdO6 : Sem.readVal prog.tags m6 bOut 0 (.ptr (.int .i8)) = some (.ptr b (Int64.ofInt (o1.toInt + 1))) := by
        rw [readVal_of_block_eq' (hne6 _ hneB.1.symm)]; exact hrdO5
      have hrdEnd6 : Sem.readVal prog.tags m6 bEnd 0 (.ptr (.int .i8)) = some (.ptr b o2) := by
        rw [readVal_of_block_eq' ((hne6 _ hneB.2.1.symm).trans (hne5 _ hne12.symm))]; exact hrdEnd4
      have hrdBv6 : Sem.readVal prog.tags m6 bBvP 0 (.ptr (.const_ avalTy)) = some (.ptr bBv oBv) := by
        rw [readVal_of_block_eq' ((hne6 _ hneB.2.2.symm).trans (hne5 _ hne13.symm))]; exact hrdBvP
      have hne6m : ∀ x, (m.blocks x).isSome → x ≠ b → m6.blocks x = m.blocks x := fun x hx hxb => by
        have hltX : x < m.nextBlock := by
          cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
        have hxOut : x ≠ bOut := by rw [hbOut]; exact Nat.ne_of_lt hltX
        exact (hne6 x hxb).trans ((hne5 x hxOut).trans (hm4Eq x hx))
      have hby6' : ∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + 1 ≤ i → blk6.bytes i = blk.bytes i := by
        intro i hi; rw [hby6 i]; split
        · exfalso; omega
        · rfl
      obtain ⟨_, hrdLen6⟩ :=
        readAVal_pres_of_disj hb hb6 hsz6 hba6 hne6m hby6' hbBv hinBv
          (disjRange_sub hdisjBv (Int.le_refl _) (by omega)) ho1lo
      rw [hrdLen] at hrdLen6
      have hlu32 : (("bv", bBvP, .ptr (.const_ avalTy)) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
          (prog.fnStatics "AMF_EncodeString" ++ prog.globalEnv)).lookup "AMF_EncodeInt32" = none := by
        rw [hstat, List.nil_append, hgenv]
        have h1 : ("AMF_EncodeInt32" == "bv") = false := by decide
        have h2 : ("AMF_EncodeInt32" == "outend") = false := by decide
        have h3 : ("AMF_EncodeInt32" == "output") = false := by decide
        simp only [List.lookup, h1, h2, h3]; exact hno "AMF_EncodeInt32" (by decide)
      have henum32 : enumConst? prog.tags "AMF_EncodeInt32" = none := by rw [htags]; cbv
      have hpr32 : prog.fnProtos "AMF_EncodeInt32" =
          some (amfTU_fn_AMF_EncodeInt32.retTy, amfTU_fn_AMF_EncodeInt32.params.map (·.ty), false) :=
        hprotos ▸ proto_AMF_EncodeInt32
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
      refine wpt_var_lval (by rfl) ?_
      refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
      refine wpt_var_fn hlu32 henum32 hpr32 ?_
      refine WPTermSep.of_exprPure rfl ?_
      refine wpt_var_rval (by rfl) trivial rfl hrdO6 ?_
      refine WPTermSep.of_exprPure rfl ?_
      refine wpt_var_rval (by rfl) trivial rfl hrdEnd6 ?_
      refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
      refine wpt_var_rval (by rfl) trivial rfl hrdBv6 ?_
      refine wpt_arrow_rval rfl hflLen trivial rfl (by rw [htags]; exact hrdLen6) ?_
      have hco32 : coerceCallArgs m6 (amfTU_fn_AMF_EncodeInt32.params.map (·.ty)) false
          [(.ptr b (Int64.ofInt (o1.toInt + 1)), .ptr (.int .i8)), (.ptr b o2, .ptr (.int .i8)), (.int .i32 len, .int .i32)] =
          some [.ptr b (Int64.ofInt (o1.toInt + 1)), .ptr b o2, .int .i32 len] := by
        simp only [amfTU_fn_AMF_EncodeInt32, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
          List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
          castVal_ptr_self (Or.inr ⟨_, _, rfl⟩), castVal_i32_self, bind, Option.bind, pure, Pure.pure,
          List.reverse, List.reverseAux]
      refine wpt_call_EncodeInt32 (hfns ▸ fn_AMF_EncodeInt32) rfl hco32
        (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
        (Or.inr (Or.inr ⟨b, Int64.ofInt (o1.toInt + 1), o2, blk6, rfl, rfl, hb6, hp6,
          by rw [h1_64]; omega, by rw [h1_64, hsz6]; omega, ho2lo, by rw [hsz6]; exact ho2hi⟩))
        (fun hfail => by exfalso; have := hfail b (Int64.ofInt (o1.toInt + 1)) o2 rfl rfl; rw [h1_64] at this; omega)
        (fun b' o1' o2' blk' m7 blk7 hEq1 hEq2 hb6' _ _ _ _ hnb7 hb7 hsz7 hp7 hal7 hba7 hne7 hby7 hbe7 => ?_)
      cases hEq1; cases hEq2; rw [hb6] at hb6'; cases hb6'
      have h5_eq : Int64.ofInt ((Int64.ofInt (o1.toInt + 1)).toInt + 4) = Int64.ofInt (o1.toInt + hdr) := by
        rw [h1_64, hhdr5]; congr 1; omega
      rw [h5_eq]
      have hbo7 : m7.blocks bOut = some blkO5 := (hne7 _ (by rw [hbo6]; rfl) hneB.1.symm).trans hbo6
      obtain ⟨m8, blkO8, hwrO8, hrdO8, hbo8, hszO8, hpO8, halO8, hnb8, hne8⟩ :=
        writeVal_stack_ptr_update (tags := prog.tags) (el := .int .i8) hbo7 hpO5 hszO5 halO5
          (Or.inr ⟨b, Int64.ofInt (o1.toInt + hdr), rfl⟩)
      refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) hwrO8 ?_
      refine wpt_discard ?_
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)
      rw [freeStack_nil_eq]
      have hb8 : m8.blocks b = some blk7 := (hne8 _ hneB.1).trans hb7
      have hne8m : ∀ x, (m.blocks x).isSome → x ≠ b → m8.blocks x = m.blocks x := fun x hx hxb => by
        have hltX : x < m.nextBlock := by
          cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
        have hxOut : x ≠ bOut := by rw [hbOut]; exact Nat.ne_of_lt hltX
        have hlive6 : (m6.blocks x).isSome := by rw [hne6m x hx hxb]; exact hx
        exact (hne8 x hxOut).trans ((hne7 x hlive6 hxb).trans (hne6m x hx hxb))
      have hby8 : ∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + hdr ≤ i → blk7.bytes i = blk.bytes i := by
        intro i hi
        have h1 := hby7 i (by rw [h1_64, hhdr5] at *; omega)
        have h2 := hby6' i (by rw [hhdr5] at *; omega)
        exact h1.trans h2
      have htag8 : m8.readBytes b o1 1 = some [.byte (if len.toInt < 65536 then 2 else 12)] := by
        simp only [hshort, ↓reduceIte]
        have hin1 : Mem.inBounds blk7 o1 1 = true := by rw [inBounds_iff, hsz7, hsz6]; omega
        unfold Mem.readBytes
        simp only [hb8, hin1, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        change [blk7.bytes (o1.toInt.toNat + 0)] = [.byte 12]
        rw [Nat.add_zero, hby7 o1.toInt.toNat (by rw [h1_64]; omega), hby6 o1.toInt.toNat]
        simp
      have hlenNat32 : len.toNat = len.toInt.toNat := by
        rw [BitVec.toInt_eq_toNat_cond] at hlenLo ⊢
        split at hlenLo
        · omega
        · omega
      have hbe8 : BeBytes m8 (.ptr b (Int64.ofInt (o1.toInt + 1))) (hdr - 1) len.toInt.toNat := by
        rw [hhdr5]; rw [hlenNat32] at hbe7
        exact beBytes_of_slice_eq hb7 hb8 rfl (fun _ _ _ => rfl) hbe7
      have hrdBv8 : Sem.readVal prog.tags m8 bBvP 0 (.ptr (.const_ avalTy)) = some (.ptr bBv oBv) := by
        have hbv6Live : (m6.blocks bBvP).isSome := by
          have : m6.blocks bBvP = m4.blocks bBvP := (hne6 _ hneB.2.2.symm).trans (hne5 _ hne13.symm)
          rw [this]; exact blocks_isSome_of_readVal hrdBvP
        rw [readVal_of_block_eq' ((hne8 _ hne13.symm).trans (hne7 _ hbv6Live hneB.2.2.symm))]
        exact hrdBv6
      exact hAfterHdr m8 blk7 blkO8 (by rw [hnb8]; exact Nat.le_trans (by rw [hnb6, hnb5]; exact Nat.le_refl _) hnb7)
        hb8 (hsz7.trans hsz6) hp7 (hal7.trans hal6) (hba7.trans hba6)
        hbo8 hszO8 hpO8 halO8 hrdO8 hrdBv8 hne8m hby8 htag8 hbe8
  -- Enter line 518 guard: `if ((bv->av_len < 65536 && output + 1 + 2 + bv->av_len > outend) || output + 1 + 4 + bv->av_len > outend)`
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl
    (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl
      (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))))
  refine wpt_var_rval (by rfl) trivial rfl hrdBvP ?_
  refine wpt_arrow_rval rfl hflLen trivial rfl hrdLen4 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  have hlt65 : applyBinary strict prog.tags m4 .lt (.int .i32 len) (.int .i32) (ofIntCast .i32 65536) (.int .i32) =
      some (.int .i32 (if len.toInt < 65536 then 1 else 0), .int .i32) := by
    have h := applyBinary_i32_lt (tags := prog.tags) (m := m4) len (BitVec.ofInt 32 65536)
    rw [show (BitVec.ofInt 32 65536).toInt = 65536 by decide] at h; exact h
  refine wpt_bin hlt65 ?_
  by_cases hshort : len.toInt < 65536
  · -- `bv->av_len < 65536` is TRUE → evaluate `output + 1 + 2 + bv->av_len > outend`
    have hcap3 : o1.toInt + 3 + len.toInt ≤ (blk.size : Int) := by
      rcases hcap with h | h <;> omega
    have h1_64 : (Int64.ofInt (o1.toInt + 1)).toInt = o1.toInt + 1 := int64_add_nat_toInt (k := 1) ho1lo (by omega) blk.sizeLt
    have h3_64 : (Int64.ofInt (o1.toInt + 3)).toInt = o1.toInt + 3 := int64_add_nat_toInt (k := 3) ho1lo (by omega) blk.sizeLt
    have h3l_64 : (Int64.ofInt (o1.toInt + 3 + len.toInt)).toInt = o1.toInt + 3 + len.toInt := by
      have : o1.toInt + 3 + len.toInt = ((o1.toInt.toNat + 3 + len.toInt.toNat : Nat) : Int) := by omega
      rw [this, int64_ofNat_toInt (by have := blk.sizeLt; omega)]
    refine wpt_logAnd_rhs (by simp [hshort]; exact isTruthy_i32_one) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut4 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    have ha1 : applyBinary strict prog.tags m4 .add (.ptr b o1) (.ptr (.int .i8)) (ofIntCast .i32 1) (.int .i32) =
        some (.ptr b (Int64.ofInt (o1.toInt + 1)), .ptr (.int .i8)) := by
      have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
      have h := applyBinary_ptr_add_i32 (tags := prog.tags) (o := o1) (el := .int .i8) (bv := BitVec.ofInt 32 1) hb4 hszI8
        (by rw [h1]; omega) (by rw [h1]; omega)
      rw [h1] at h; exact h
    refine wpt_bin ha1 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    have ha2 : applyBinary strict prog.tags m4 .add (.ptr b (Int64.ofInt (o1.toInt + 1))) (.ptr (.int .i8))
        (ofIntCast .i32 2) (.int .i32) = some (.ptr b (Int64.ofInt (o1.toInt + 3)), .ptr (.int .i8)) := by
      have h2 : (BitVec.ofInt 32 2).toInt = 2 := by decide
      have h := applyBinary_ptr_add_i32 (el := .int .i8) (bv := BitVec.ofInt 32 2) hb4 hszI8
        (o := Int64.ofInt (o1.toInt + 1)) (by rw [h1_64, h2]; omega) (by rw [h1_64, h2]; omega)
      rw [h1_64, h2, show o1.toInt + 1 + 2 = o1.toInt + 3 by omega] at h
      exact h
    refine wpt_bin ha2 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdBvP ?_
    refine wpt_arrow_rval rfl hflLen trivial rfl hrdLen4 ?_
    have haL : applyBinary strict prog.tags m4 .add (.ptr b (Int64.ofInt (o1.toInt + 3))) (.ptr (.int .i8))
        (.int .i32 len) (.int .i32) = some (.ptr b (Int64.ofInt (o1.toInt + 3 + len.toInt)), .ptr (.int .i8)) := by
      have h := applyBinary_ptr_add_i32 (el := .int .i8) (bv := len) hb4 hszI8
        (o := Int64.ofInt (o1.toInt + 3)) (by rw [h3_64]; omega) (by rw [h3_64]; omega)
      rwa [h3_64] at h
    refine wpt_bin haL ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdEnd4 ?_
    have hgt3 : applyBinary strict prog.tags m4 .gt (.ptr b (Int64.ofInt (o1.toInt + 3 + len.toInt))) (.ptr (.int .i8))
        (.ptr b o2) (.ptr (.int .i8)) =
        some (.int .i32 (if o1.toInt + 3 + len.toInt > o2.toInt then 1 else 0), .int .i32) := by
      have h := applyBinary_ptr_gt (tags := prog.tags) (el := .int .i8) hb4 (o1 := Int64.ofInt (o1.toInt + 3 + len.toInt)) (o2 := o2)
        (by rw [h3l_64]; omega) (by rw [h3l_64]; omega) ho2lo ho2hi
      rwa [h3l_64] at h
    refine wpt_bin hgt3 ?_
    by_cases hgt3C : o1.toInt + 3 + len.toInt > o2.toInt
    · refine wpt_logAnd_end (by simp [hgt3C]; exact isTruthy_i32_one) ?_
      refine wpt_logOr_short isTruthy_i32_one ?_
      refine wpt_branch isTruthy_i32_one ?_
      exact hRetNull (by omega)
    · refine wpt_logAnd_end (by simp [hgt3C]; exact isTruthy_i32_zero) ?_
      refine wpt_logOr_rhs isTruthy_i32_zero ?_
      have hcap5 : o1.toInt + 5 + len.toInt ≤ (blk.size : Int) := by
        rcases hcap with h | h
        · exact h
        · omega
      refine hEvalRhs hcap5 ?_
      by_cases hgt5C : o1.toInt + 5 + len.toInt > o2.toInt
      · refine wpt_logOr_end (by simp [hgt5C]; exact isTruthy_i32_one) ?_
        refine wpt_branch isTruthy_i32_one ?_
        exact hRetNull (by omega)
      · refine wpt_logOr_end (by simp [hgt5C]; exact isTruthy_i32_zero) ?_
        refine wpt_branch isTruthy_i32_zero ?_
        exact hBody (by omega)
  · -- `bv->av_len < 65536` is FALSE → short-circuit `&&`, evaluate RHS `output + 1 + 4 + bv->av_len > outend`
    refine wpt_logAnd_short (by simp [hshort]; exact isTruthy_i32_zero) ?_
    refine wpt_logOr_rhs isTruthy_i32_zero ?_
    have hcap5 : o1.toInt + 5 + len.toInt ≤ (blk.size : Int) := by
      rcases hcap with h | h
      · exact h
      · omega
    refine hEvalRhs hcap5 ?_
    by_cases hgt5C : o1.toInt + 5 + len.toInt > o2.toInt
    · refine wpt_logOr_end (by simp [hgt5C]; exact isTruthy_i32_one) ?_
      refine wpt_branch isTruthy_i32_one ?_
      exact hRetNull (by omega)
    · refine wpt_logOr_end (by simp [hgt5C]; exact isTruthy_i32_zero) ?_
      refine wpt_branch isTruthy_i32_zero ?_
      exact hBody (by omega)

theorem encodeString_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_EncodeString_contract.paramTys.length)
    (hpre : AMF_EncodeString_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_EncodeString" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_EncodeString_contract.retTy rv ∧
        AMF_EncodeString_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_EncodeString" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_EncodeString" b ∨
          AMF_EncodeString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨output, outend, bv, rfl⟩ : ∃ a b c, args = [a, b, c] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> first | exact ⟨a, b, c, rfl⟩ | cases hlen
  obtain ⟨hdisjOut, b, o1, o2, blk, len, rfl, rfl, hb, hperm, ho1lo, ho1hi, ho2lo, ho2hi,
    ⟨⟨bBv, oBv, blkBv, rfl, hbBv, hinBv, _⟩, hrdLen, hlenLo⟩, hcap, hwritePre⟩ := hpre
  have htags := hInit.1
  have hszA : sizeofTy prog.tags (.structTy "AVal") = 16 := by rw [htags]; exact sizeof_AVal
  rw [hszA] at hinBv
  have hdisj : ∀ x, AMF_EncodeString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr b o1, .ptr b o2, .ptr bBv oBv] x → ¬ LibGlobals os0.errnoBlk m0 x := by
    intro x hm
    simp only [AMF_EncodeString_contract, writes, List.mem_singleton, exists_eq_left, PtrBlock, Option.some.injEq] at hm
    subst hm; exact hdisjOut b rfl
  have hco : coerceCallArgs m (amfTU_fn_AMF_EncodeString.params.map (·.ty)) false
      [(.ptr b o1, .void), (.ptr b o2, .void), (.ptr bBv oBv, .void)] =
      some [.ptr b o1, .ptr b o2, .ptr bBv oBv] := by
    simp [amfTU_fn_AMF_EncodeString, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  have hrdLen' : Sem.readVal baseTags m bBv (Int64.ofInt (oBv.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 len) := by
    unfold readField? at hrdLen; rw [htags, field_AVal_len] at hrdLen; exact hrdLen
  have hwritePre' : o1.toInt + 5 + len.toInt ≤ o2.toInt →
      let hdr : Nat := if len.toInt < 65536 then 3 else 5
      AmfDisjRange (.ptr b o1) (hdr + len.toInt.toNat) (.ptr bBv oBv) 16 ∧
      ∃ bs os_ blkS,
        Sem.readVal baseTags m bBv oBv (.ptr (.int .i8)) = some (.ptr bs os_) ∧
        m.blocks bs = some blkS ∧ Mem.inBounds blkS os_ len.toInt.toNat = true ∧
        AmfDisjRange (.ptr b o1) (hdr + len.toInt.toNat) (.ptr bs os_) len.toInt.toNat := by
    intro hroom
    obtain ⟨hd1, bs, os_, blkS, hv, hbs, hinS, hd2⟩ := hwritePre hroom
    simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind] at hv
    exact ⟨hd1, bs, os_, blkS, hv, hbs, hinS, hd2⟩
  refine amf_mem_bridge (allowed := AMF_EncodeString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr b o1, .ptr b o2, .ptr bBv oBv])
    hInit hdbg hlg hdisj proto_AMF_EncodeString ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_EncodeString hInit hd hco hb hperm ho1lo ho1hi ho2lo ho2hi hbBv hinBv hrdLen' hlenLo hcap hwritePre' ?_ ?_
  · intro hlt m' hnb heq
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inl rfl)) ⟨⟨by simp [hnb], fun x hx _ => by
      rw [freeStack_blocks_of_not_mem (by simp)]; exact heq x hx⟩, Or.inl rfl,
      ⟨b, o1, o2, len, rfl, rfl, hrdLen, Or.inr ⟨hlt, rfl⟩⟩⟩
  · intro hroom m' blk' bs os_ raw hnb hb' _ _ _ _ heq _ htag hbe hrdVal hraw hraw'
    have hm'eq : m'.freeStack [] = m' := by cases m'; simp [Mem.freeStack]
    have hrdValF : readField? prog.tags m (.ptr bBv oBv) "AVal" "av_val" = some (.ptr bs os_) := by
      simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind]; exact hrdVal
    have hptrEq : Val.ptr b (Int64.ofInt ((o1.toInt + if len.toInt < 65536 then 3 else 5) + len.toInt)) =
        Val.ptr b (Int64.ofInt (o1.toInt + ((if len.toInt < 65536 then (3 : Nat) else 5 : Nat) : Int) + len.toInt)) := by
      by_cases h : len.toInt < 65536 <;> simp [h]
    have hrawEq : m'.readBytes b (Int64.ofInt (o1.toInt + ((if len.toInt < 65536 then (3 : Nat) else 5 : Nat) : Int))) len.toInt.toNat = some raw := by
      by_cases h : len.toInt < 65536 <;> simpa [h] using hraw'
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ⟨⟨by simp [hnb], fun x hx hna => ?_⟩,
      Or.inr ⟨_, _, rfl⟩, ⟨b, o1, o2, len, rfl, rfl, hrdLen, Or.inl ⟨hroom, hptrEq,
        by rwa [hm'eq], by rwa [hm'eq],
        bs, os_, raw, hrdValF, hraw, hm'eq.symm ▸ hrawEq⟩⟩⟩
    have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeString_contract, writes, PtrBlock])
    rw [freeStack_blocks_of_not_mem (by simp)]; exact heq x hx hxb

/-! ## 4. Shared Named-Prefix Combinator & `AMF_EncodeNamedString` / `Number` / `Boolean` -/

/-- Evaluates the shared 4-statement prefix of `AMF_EncodeNamedString`, `AMF_EncodeNamedNumber`,
and `AMF_EncodeNamedBoolean`:
```c
if (output + 2 + strName->av_len > outend) return ((void *)0);
output = AMF_EncodeInt16(output, outend, strName->av_len);
memcpy(output, strName->av_val, strName->av_len);
output += strName->av_len;
```
-/

theorem wpt_named_prefix {prog : Prog} {env : Env} {m0 m m4 : Mem} {os0 os : OSState}
    {envL : Env} {blksL : List BlockId} {bOut bEnd bNameP : BlockId}
    {b bN : BlockId} {o1 o2 oN : Int64} {blk blkN : Block} {nlen : BitVec 32}
    {tailStmt : CStmt} {fnBody : CStmt} {Φ : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hluOut : envL.lookup "output" = some (bOut, .ptr (.int .i8)))
    (hluEnd : envL.lookup "outend" = some (bEnd, .ptr (.int .i8)))
    (hluName : envL.lookup "strName" = some (bNameP, .ptr (.const_ avalTy)))
    (hlu16 : envL.lookup "AMF_EncodeInt16" = none)
    (hluMc : envL.lookup "memcpy" = none)
    (hnb4 : m.nextBlock ≤ m4.nextBlock)
    (hm4Eq : ∀ x, (m.blocks x).isSome → m4.blocks x = m.blocks x)
    (hb : m.blocks b = some blk) (hperm : blk.perm = .rw)
    (ho1lo : 0 ≤ o1.toInt) (ho1hi : o1.toInt ≤ (blk.size : Int))
    (ho2lo : 0 ≤ o2.toInt) (ho2hi : o2.toInt ≤ (blk.size : Int))
    (hbN : m.blocks bN = some blkN) (hinN : Mem.inBounds blkN oN 16 = true)
    (hrdNLen : Sem.readVal baseTags m bN (Int64.ofInt (oN.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 nlen))
    (hnlenLo : 0 ≤ nlen.toInt)
    (hcapN : o1.toInt + 2 + nlen.toInt ≤ (blk.size : Int))
    (hbo4 : ∃ blkO, m4.blocks bOut = some blkO ∧ blkO.size = 8 ∧ blkO.perm = .rw ∧ blkO.align = 8)
    (hrdOut4 : Sem.readVal prog.tags m4 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1))
    (hrdEnd4 : Sem.readVal prog.tags m4 bEnd 0 (.ptr (.int .i8)) = some (.ptr b o2))
    (hrdName4 : Sem.readVal prog.tags m4 bNameP 0 (.ptr (.const_ avalTy)) = some (.ptr bN oN))
    (hbOutLive : bOut ∈ blksL) (hbEndLive : bEnd ∈ blksL) (hbNameLive : bNameP ∈ blksL)
    (hblksFresh : ∀ x ∈ blksL, m.nextBlock ≤ x)
    (hneO_E : bOut ≠ bEnd) (hneO_N : bOut ≠ bNameP)
    (hwriteN : o1.toInt + 2 + nlen.toInt ≤ o2.toInt →
      AmfDisjRange (.ptr b o1) (2 + nlen.toInt.toNat) (.ptr bN oN) 16 ∧
      ∃ bs os_ blkS,
        Sem.readVal baseTags m bN oN (.ptr (.int .i8)) = some (.ptr bs os_) ∧
        m.blocks bs = some blkS ∧ Mem.inBounds blkS os_ nlen.toInt.toNat = true ∧
        AmfDisjRange (.ptr b o1) (2 + nlen.toInt.toNat) (.ptr bs os_) nlen.toInt.toNat)
    (hkFail : o2.toInt < o1.toInt + 2 + nlen.toInt →
      Φ .null (((m4.freeStack []).freeStack blksL).freeStack []) os)
    (hkNext : o1.toInt + 2 + nlen.toInt ≤ o2.toInt →
      ∀ (mP : Mem) (blkP : Block) (bs : BlockId) (os_ : Int64) (rawN : List MemByte),
        m.nextBlock ≤ mP.nextBlock →
        mP.blocks b = some blkP → blkP.size = blk.size → blkP.perm = .rw → blkP.align = blk.align →
        blkP.baseAddr = blk.baseAddr →
        Sem.readVal prog.tags mP bOut 0 (.ptr (.int .i8)) = some (.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt))) →
        Sem.readVal prog.tags mP bEnd 0 (.ptr (.int .i8)) = some (.ptr b o2) →
        (∀ x, (m4.blocks x).isSome → x ≠ b → x ≠ bOut → mP.blocks x = m4.blocks x) →
        (∀ x, (m.blocks x).isSome → x ≠ b → mP.blocks x = m.blocks x) →
        (∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + 2 + nlen.toInt.toNat ≤ i → blkP.bytes i = blk.bytes i) →
        BeBytes mP (.ptr b o1) 2 (nlen.toInt.toNat % 65536) →
        Sem.readVal baseTags m bN oN (.ptr (.int .i8)) = some (.ptr bs os_) →
        m.readBytes bs os_ nlen.toInt.toNat = some rawN →
        mP.readBytes b (Int64.ofInt (o1.toInt + 2)) nlen.toInt.toNat = some rawN →
        WPTermSep prog strict memExt
          (.running (.stmt .nop) envL [] mP os
            (.stmts [tailStmt] (.blockEnd envL blksL
              (.callFrame env [] (.ptr (.int .i8)) fnBody [] .returnVal (.stop (.ptr (.int .i8))))))) Φ) :
    WPTermSep prog strict memExt
      (.running (.stmt (.block [
        .ifStmt (.binary .gt (.binary .add (.binary .add (.var "output") (.lit 2 .i32 .none .dec none))
            (.arrow (.var "strName") "av_len")) (.var "outend"))
          (.returnStmt (some (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none))))) none,
        .expr (.assign .eq (.var "output") (.call (.var "AMF_EncodeInt16") [.var "output", .var "outend", .arrow (.var "strName") "av_len"])),
        .expr (.call (.var "memcpy") [.var "output", .arrow (.var "strName") "av_val", .arrow (.var "strName") "av_len"]),
        .expr (.assign .addEq (.var "output") (.arrow (.var "strName") "av_len")),
        tailStmt])) envL blksL m4 os
        (.callFrame env [] (.ptr (.int .i8)) fnBody [] .returnVal (.stop (.ptr (.int .i8))))) Φ := by
  have htags := hInit.1
  have hfns := hInit.2.2.1
  have hprotos := hInit.2.2.2.1
  have hszI8 : sizeofTy prog.tags (.int .i8) = 1 := by unfold sizeofTy sizeofAux; rfl
  have hflLen : fieldLayout? prog.tags (.const_ avalTy) "av_len" = some (8, .int .i32) := by rw [htags]; cbv
  have hflVal : fieldLayout? prog.tags (.const_ avalTy) "av_val" = some (0, .ptr (.int .i8)) := by rw [htags]; cbv
  have hb4 : m4.blocks b = some blk := (hm4Eq b (by rw [hb]; rfl)).trans hb
  have hltB := C99.Proof.lt_nextBlock_of_some hb
  have hneB_O : b ≠ bOut := Nat.ne_of_lt (Nat.lt_of_lt_of_le hltB (hblksFresh _ hbOutLive))
  have hneB_E : b ≠ bEnd := Nat.ne_of_lt (Nat.lt_of_lt_of_le hltB (hblksFresh _ hbEndLive))
  have hneB_N : b ≠ bNameP := Nat.ne_of_lt (Nat.lt_of_lt_of_le hltB (hblksFresh _ hbNameLive))
  have hrdNLen4 : Sem.readVal prog.tags m4 bN (Int64.ofInt (oN.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 nlen) := by
    rw [htags, readVal_of_block_eq' (hm4Eq bN (by rw [hbN]; rfl))]; exact hrdNLen
  have h2_64 : (Int64.ofInt (o1.toInt + 2)).toInt = o1.toInt + 2 := int64_add_nat_toInt (k := 2) ho1lo (by omega) blk.sizeLt
  have h2n_64 : (Int64.ofInt (o1.toInt + 2 + nlen.toInt)).toInt = o1.toInt + 2 + nlen.toInt := by
    have : o1.toInt + 2 + nlen.toInt = ((o1.toInt.toNat + 2 + nlen.toInt.toNat : Nat) : Int) := by omega
    rw [this, int64_ofNat_toInt (by have := blk.sizeLt; omega)]
  -- Step 1: `if (output + 2 + strName->av_len > outend) return ((void *)0);`
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
  refine wpt_var_rval hluOut trivial rfl hrdOut4 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  have ha2 : applyBinary strict prog.tags m4 .add (.ptr b o1) (.ptr (.int .i8)) (ofIntCast .i32 2) (.int .i32) =
      some (.ptr b (Int64.ofInt (o1.toInt + 2)), .ptr (.int .i8)) := by
    have h2 : (BitVec.ofInt 32 2).toInt = 2 := by decide
    have h := applyBinary_ptr_add_i32 (tags := prog.tags) (o := o1) (el := .int .i8) (bv := BitVec.ofInt 32 2) hb4 hszI8
      (by rw [h2]; omega) (by rw [h2]; omega)
    rw [h2] at h; exact h
  refine wpt_bin ha2 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_var_rval hluName trivial rfl hrdName4 ?_
  refine wpt_arrow_rval rfl hflLen trivial rfl hrdNLen4 ?_
  have haN : applyBinary strict prog.tags m4 .add (.ptr b (Int64.ofInt (o1.toInt + 2))) (.ptr (.int .i8))
      (.int .i32 nlen) (.int .i32) = some (.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)), .ptr (.int .i8)) := by
    have h := applyBinary_ptr_add_i32 (el := .int .i8) (bv := nlen) hb4 hszI8
      (o := Int64.ofInt (o1.toInt + 2)) (by rw [h2_64]; omega) (by rw [h2_64]; omega)
    rwa [h2_64] at h
  refine wpt_bin haN ?_
  refine WPTermSep.of_exprPure rfl ?_
  refine wpt_var_rval hluEnd trivial rfl hrdEnd4 ?_
  have hgtN : applyBinary strict prog.tags m4 .gt (.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt))) (.ptr (.int .i8))
      (.ptr b o2) (.ptr (.int .i8)) =
      some (.int .i32 (if o1.toInt + 2 + nlen.toInt > o2.toInt then 1 else 0), .int .i32) := by
    have h := applyBinary_ptr_gt (tags := prog.tags) (el := .int .i8) hb4 (o1 := Int64.ofInt (o1.toInt + 2 + nlen.toInt)) (o2 := o2)
      (by rw [h2n_64]; omega) (by rw [h2n_64]; omega) ho2lo ho2hi
    rwa [h2n_64] at h
  refine wpt_bin hgtN ?_
  by_cases hfailC : o1.toInt + 2 + nlen.toInt > o2.toInt
  · refine wpt_branch (by simp [hfailC]; exact isTruthy_i32_one) ?_
    simp only [↓reduceIte]
    refine WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_cast (cv := .null) (by simp [castVal, ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
    refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inl rfl))
      (wpt_return_stop rfl (castVal_ptr_self (Or.inl rfl)) (hkFail (by omega)))
  · -- Guard passed: `o1 + 2 + nlen ≤ o2`
    have hroomN : o1.toInt + 2 + nlen.toInt ≤ o2.toInt := by omega
    obtain ⟨hdisjN, bs, os_, blkS, hrdValN, hbs, hinS, hdisjS⟩ := hwriteN hroomN
    obtain ⟨rawN, hrawN⟩ : ∃ raw, m.readBytes bs os_ nlen.toInt.toNat = some raw := by
      unfold Mem.readBytes; simp only [hbs, hinS, guard_true, bind, Option.bind, pure, Pure.pure]; exact ⟨_, rfl⟩
    obtain ⟨blkO4, hbo4', hszO4, hpO4, halO4⟩ := hbo4
    refine wpt_branch (by simp [hfailC]; exact isTruthy_i32_zero) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Step 2: `output = AMF_EncodeInt16(output, outend, strName->av_len);`
    have henum16 : enumConst? prog.tags "AMF_EncodeInt16" = none := by rw [htags]; cbv
    have hpr16 : prog.fnProtos "AMF_EncodeInt16" =
        some (amfTU_fn_AMF_EncodeInt16.retTy, amfTU_fn_AMF_EncodeInt16.params.map (·.ty), false) :=
      hprotos ▸ proto_AMF_EncodeInt16
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_lval hluOut ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_fn hlu16 henum16 hpr16 ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval hluOut trivial rfl hrdOut4 ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval hluEnd trivial rfl hrdEnd4 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval hluName trivial rfl hrdName4 ?_
    refine wpt_arrow_rval rfl hflLen trivial rfl hrdNLen4 ?_
    have hco16 : coerceCallArgs m4 (amfTU_fn_AMF_EncodeInt16.params.map (·.ty)) false
        [(.ptr b o1, .ptr (.int .i8)), (.ptr b o2, .ptr (.int .i8)), (.int .i32 nlen, .int .i32)] =
        some [.ptr b o1, .ptr b o2, .int .i16 (BitVec.ofInt 16 nlen.toInt)] := by
      simp [amfTU_fn_AMF_EncodeInt16, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        ofIntCast, IntKind.bits, IntKind.signed]
    refine wpt_call_EncodeInt16 (hfns ▸ fn_AMF_EncodeInt16) rfl hco16
      (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
      (Or.inr (Or.inr ⟨b, o1, o2, blk, rfl, rfl, hb4, hperm, ho1lo, ho1hi, ho2lo, ho2hi⟩))
      (fun hfail => by exfalso; have := hfail b o1 o2 rfl rfl; omega)
      (fun b' o1' o2' blk' m5 blk5 hEq1 hEq2 hb4' _ _ _ _ hnb5 hb5 hsz5 hp5 hal5 hba5 hne5 hby5 hbe5 => ?_)
    cases hEq1; cases hEq2; rw [hb4] at hb4'; cases hb4'
    have hbo5 : m5.blocks bOut = some blkO4 := (hne5 _ (by rw [hbo4']; rfl) hneB_O.symm).trans hbo4'
    obtain ⟨m6, blkO6, hwrO6, hrdO6, hbo6, hszO6, hpO6, halO6, hnb6, hne6⟩ :=
      writeVal_stack_ptr_update (tags := prog.tags) (el := .int .i8) hbo5 hpO4 hszO4 halO4
        (Or.inr ⟨b, Int64.ofInt (o1.toInt + 2), rfl⟩)
    refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) hwrO6 ?_
    refine wpt_discard ?_
    -- Step 3: `memcpy(output, strName->av_val, strName->av_len);`
    have hb6 : m6.blocks b = some blk5 := (hne6 _ hneB_O).trans hb5
    have hne6_4 : ∀ x, (m4.blocks x).isSome → x ≠ b → x ≠ bOut → m6.blocks x = m4.blocks x :=
      fun x hx hxb hxo => (hne6 x hxo).trans (hne5 x hx hxb)
    have hne6_m : ∀ x, (m.blocks x).isSome → x ≠ b → m6.blocks x = m.blocks x := fun x hx hxb => by
      have hltX : x < m.nextBlock := by
        cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
      have hxO : x ≠ bOut := Nat.ne_of_lt (Nat.lt_of_lt_of_le hltX (hblksFresh _ hbOutLive))
      exact (hne6_4 x (by rw [hm4Eq x hx]; exact hx) hxb hxO).trans (hm4Eq x hx)
    have hNameLive4 : (m4.blocks bNameP).isSome := blocks_isSome_of_readVal hrdName4
    have hEndLive4 : (m4.blocks bEnd).isSome := blocks_isSome_of_readVal hrdEnd4
    have hrdName6 : Sem.readVal prog.tags m6 bNameP 0 (.ptr (.const_ avalTy)) = some (.ptr bN oN) := by
      rw [readVal_of_block_eq' (hne6_4 _ hNameLive4 hneB_N.symm hneO_N.symm)]; exact hrdName4
    obtain ⟨hrdVal6, hrdLen6⟩ :=
      readAVal_pres_of_disj hb hb6 hsz5 hba5 hne6_m hby5 hbN hinN
        (disjRange_sub hdisjN (Int.le_refl _) (by omega)) ho1lo
    rw [hrdValN] at hrdVal6; rw [hrdNLen] at hrdLen6
    have henumMc : enumConst? prog.tags "memcpy" = none := by rw [htags]; cbv
    have hprMc : prog.fnProtos "memcpy" =
        some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)], false) :=
      hprotos ▸ proto_memcpy
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_fn hluMc henumMc hprMc ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval hluOut trivial rfl hrdO6 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval hluName trivial rfl hrdName6 ?_
    refine wpt_arrow_rval rfl hflVal trivial rfl (by rw [Props.int64_ofInt_add_zero, htags]; exact hrdVal6) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval hluName trivial rfl hrdName6 ?_
    refine wpt_arrow_rval rfl hflLen trivial rfl (by rw [htags]; exact hrdLen6) ?_
    have hcoMc : coerceCallArgs m6 [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false
        [(.ptr b (Int64.ofInt (o1.toInt + 2)), .ptr (.int .i8)), (.ptr bs os_, .ptr (.int .i8)), (.int .i32 nlen, .int .i32)] =
        some [.ptr b (Int64.ofInt (o1.toInt + 2)), .ptr bs os_, .int .u64 (BitVec.ofNat 64 nlen.toInt.toNat)] := by
      simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length, beq_self_eq_true, guard_true,
        List.zip, List.zipWith, List.mapM, List.mapM.loop, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        ofIntCast, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux]
      congr 3
      have hlenEq : nlen.toInt = (nlen.toInt.toNat : Int) := by omega
      rw [hlenEq, BitVec.ofInt_natCast, Int.toNat_natCast]
    have hdisjMc : Libc.ptrDisjointOrEq b (Int64.ofInt (o1.toInt + 2)) bs os_ nlen.toInt.toNat = true :=
      ptrDisjointOrEq_of_disjRange (disjRange_sub hdisjS (by rw [h2_64]; omega) (by rw [h2_64]; omega))
    have hinD6 : Mem.inBounds blk5 (Int64.ofInt (o1.toInt + 2)) nlen.toInt.toNat = true := by
      rw [inBounds_iff, h2_64, hsz5]; omega
    have hloS : 0 ≤ os_.toInt := (inBounds_iff.mp hinS).1
    have hraw6 : m6.readBytes bs os_ nlen.toInt.toNat = some rawN := by
      rw [readBytes_pres_of_disj hb hb6 hsz5 hne6_m hby5 (disjRange_sub hdisjS (Int.le_refl _) (by omega))
        ho1lo hloS (by rw [hbs]; rfl)]
      exact hrawN
    obtain ⟨blkS6, hbs6⟩ : ∃ blkS6, m6.blocks bs = some blkS6 := by
      by_cases hsb : bs = b
      · subst hsb; exact ⟨blk5, hb6⟩
      · exact ⟨blkS, (hne6_m bs (by rw [hbs]; rfl) hsb).trans hbs⟩
    refine wpt_call_memcpy rfl (hfns ▸ fn_memcpy_none) rfl hcoMc hdisjMc hb6 hp5 hinD6 hbs6 hraw6 ?_
    intro m7 blk7 hwr7 hb7 hsz7 hp7 hal7 hba7 hnb7 hne7 hby7 hraw7
    refine wpt_discard ?_
    -- Step 4: `output += strName->av_len;`
    have hbo7 : m7.blocks bOut = some blkO6 := (hne7 _ hneB_O.symm).trans hbo6
    have hrdO7 : Sem.readVal prog.tags m7 bOut 0 (.ptr (.int .i8)) = some (.ptr b (Int64.ofInt (o1.toInt + 2))) := by
      rw [readVal_of_block_eq' (hne7 _ hneB_O.symm)]; exact hrdO6
    have hrdName7 : Sem.readVal prog.tags m7 bNameP 0 (.ptr (.const_ avalTy)) = some (.ptr bN oN) := by
      rw [readVal_of_block_eq' (hne7 _ hneB_N.symm)]; exact hrdName6
    have hne7_4 : ∀ x, (m4.blocks x).isSome → x ≠ b → x ≠ bOut → m7.blocks x = m4.blocks x :=
      fun x hx hxb hxo => (hne7 x hxb).trans (hne6_4 x hx hxb hxo)
    have hne7_m : ∀ x, (m.blocks x).isSome → x ≠ b → m7.blocks x = m.blocks x :=
      fun x hx hxb => (hne7 x hxb).trans (hne6_m x hx hxb)
    have hby7_m : ∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + 2 + nlen.toInt.toNat ≤ i → blk7.bytes i = blk.bytes i := by
      intro i hi; exact (hby7 i (by rw [h2_64]; omega)).trans (hby5 i (by omega))
    obtain ⟨_, hrdLen7⟩ :=
      readAVal_pres_of_disj hb hb7 (hsz7.trans hsz5) (hba7.trans hba5) hne7_m
        (fun i hi => hby7_m i (by omega)) hbN hinN hdisjN ho1lo
    rw [hrdNLen] at hrdLen7
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_lval hluOut ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval hluName trivial rfl hrdName7 ?_
    refine wpt_arrow_rval rfl hflLen trivial rfl (by rw [htags]; exact hrdLen7) ?_
    have haddN : applyBinary strict prog.tags m7 .add (.ptr b (Int64.ofInt (o1.toInt + 2))) (.ptr (.int .i8))
        (.int .i32 nlen) (.int .i32) = some (.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)), .ptr (.int .i8)) := by
      have h := applyBinary_ptr_add_i32 (el := .int .i8) (bv := nlen) hb7 hszI8
        (o := Int64.ofInt (o1.toInt + 2)) (by rw [h2_64]; omega) (by rw [h2_64, hsz7, hsz5]; omega)
      rwa [h2_64] at h
    obtain ⟨m8, blkO8, hwrO8, hrdO8, _, _, _, _, hnb8, hne8⟩ :=
      writeVal_stack_ptr_update (tags := prog.tags) (el := .int .i8) hbo7 hpO6 hszO6 halO6
        (Or.inr ⟨b, Int64.ofInt (o1.toInt + 2 + nlen.toInt), rfl⟩)
    refine wpt_assign_bin_scalar rfl rfl hrdO7 haddN (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) hwrO8 ?_
    refine wpt_discard ?_
    have hb8 : m8.blocks b = some blk7 := (hne8 _ hneB_O).trans hb7
    have hrdEnd8 : Sem.readVal prog.tags m8 bEnd 0 (.ptr (.int .i8)) = some (.ptr b o2) := by
      rw [readVal_of_block_eq' ((hne8 _ hneO_E.symm).trans (hne7_4 _ hEndLive4 hneB_E.symm hneO_E.symm))]; exact hrdEnd4
    have hne8_4 : ∀ x, (m4.blocks x).isSome → x ≠ b → x ≠ bOut → m8.blocks x = m4.blocks x :=
      fun x hx hxb hxo => (hne8 x hxo).trans (hne7_4 x hx hxb hxo)
    have hne8_m : ∀ x, (m.blocks x).isSome → x ≠ b → m8.blocks x = m.blocks x := fun x hx hxb => by
      have hltX : x < m.nextBlock := by
        cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
      have hxO : x ≠ bOut := Nat.ne_of_lt (Nat.lt_of_lt_of_le hltX (hblksFresh _ hbOutLive))
      exact (hne8 x hxO).trans (hne7_m x hx hxb)
    have hmod16 : (BitVec.ofInt 16 nlen.toInt).toNat = nlen.toInt.toNat % 65536 := by
      have hle : nlen.toInt = (nlen.toInt.toNat : Int) := by omega
      rw [hle, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; rfl
    have hbe8 : BeBytes m8 (.ptr b o1) 2 (nlen.toInt.toNat % 65536) := by
      rw [hmod16] at hbe5
      have hbe7 : BeBytes m7 (.ptr b o1) 2 (nlen.toInt.toNat % 65536) :=
        beBytes_of_slice_eq hb5 hb7 hsz7 (fun i hi1 hi2 => hby7 i (by rw [h2_64]; omega)) hbe5
      exact beBytes_of_slice_eq hb7 hb8 rfl (fun _ _ _ => rfl) hbe7
    have hraw8 : m8.readBytes b (Int64.ofInt (o1.toInt + 2)) nlen.toInt.toNat = some rawN := by
      unfold Mem.readBytes at hraw7 ⊢; rw [hb7] at hraw7; rw [hb8]; exact hraw7
    exact hkNext hroomN m8 blk7 bs os_ rawN
      (by rw [hnb8, hnb7, hnb6]; exact Nat.le_trans hnb4 hnb5)
      hb8 (hsz7.trans hsz5) hp7 (hal7.trans hal5) (hba7.trans hba5)
      hrdO8 hrdEnd8 hne8_4 hne8_m hby7_m hbe8 hrdValN hrawN hraw8

theorem encodeNamedBoolean_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_EncodeNamedBoolean_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ AMF_EncodeNamedBoolean_contract.paramTys.zip args → ValHasCTy ty v)
    (hpre : AMF_EncodeNamedBoolean_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_EncodeNamedBoolean" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_EncodeNamedBoolean_contract.retTy rv ∧
        AMF_EncodeNamedBoolean_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_EncodeNamedBoolean" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_EncodeNamedBoolean" b ∨
          AMF_EncodeNamedBoolean_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨output, outend, strName, bValV, rfl⟩ : ∃ a b c d, args = [a, b, c, d] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> first | exact ⟨a, b, c, d, rfl⟩ | cases hlen
  obtain ⟨bVal, rfl⟩ : ValHasCTy (.int .i32) bValV := htyped _ _ (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨hdisjOut, b, o1, o2, blk, nlen, rfl, rfl, hb, hperm, ho1lo, ho1hi, ho2lo, ho2hi,
    ⟨⟨bN, oN, blkN, rfl, hbN, hinN, _⟩, hrdNLen, hnlenLo⟩, hcapN, hwriteN⟩ := hpre
  have htags := hInit.1; have hgenv := hInit.2.1; have hfns := hInit.2.2.1
  have hprotos := hInit.2.2.2.1; have hstat := hInit.2.2.2.2.1; have hno := hInit.2.2.2.2.2.2.1
  have hszA : sizeofTy prog.tags (.structTy "AVal") = 16 := by rw [htags]; exact sizeof_AVal
  rw [hszA] at hinN
  have hdisj : ∀ x, AMF_EncodeNamedBoolean_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr b o1, .ptr b o2, .ptr bN oN, .int .i32 bVal] x → ¬ LibGlobals os0.errnoBlk m0 x := by
    intro x hm
    simp only [AMF_EncodeNamedBoolean_contract, writes, List.mem_singleton, exists_eq_left, PtrBlock, Option.some.injEq] at hm
    subst hm; exact hdisjOut b rfl
  have hco : coerceCallArgs m (amfTU_fn_AMF_EncodeNamedBoolean.params.map (·.ty)) false
      [(.ptr b o1, .void), (.ptr b o2, .void), (.ptr bN oN, .void), (.int .i32 bVal, .void)] =
      some [.ptr b o1, .ptr b o2, .ptr bN oN, .int .i32 bVal] := by
    simp only [amfTU_fn_AMF_EncodeNamedBoolean, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
      List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast, IntKind.signed, IntKind.bits,
      bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux,
      Option.some.injEq, List.cons.injEq, true_and, and_true]
    congr 1; exact BitVec.ofInt_toInt
  have hrdNLen' : Sem.readVal baseTags m bN (Int64.ofInt (oN.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 nlen) := by
    simp only [readField?, htags, field_AVal_len, bind, Option.bind] at hrdNLen; exact hrdNLen
  have hwriteN' : o1.toInt + 2 + nlen.toInt ≤ o2.toInt →
      AmfDisjRange (.ptr b o1) (2 + nlen.toInt.toNat) (.ptr bN oN) 16 ∧
      ∃ bs os_ blkS, Sem.readVal baseTags m bN oN (.ptr (.int .i8)) = some (.ptr bs os_) ∧
        m.blocks bs = some blkS ∧ Mem.inBounds blkS os_ nlen.toInt.toNat = true ∧
        AmfDisjRange (.ptr b o1) (2 + nlen.toInt.toNat) (.ptr bs os_) nlen.toInt.toNat := by
    intro hr; obtain ⟨hd1, bs, os_, blkS, hv, hbs, hinS, hd2⟩ := hwriteN hr
    simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind] at hv
    exact ⟨hd1, bs, os_, blkS, hv, hbs, hinS, hd2⟩
  refine amf_mem_bridge (allowed := AMF_EncodeNamedBoolean_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr b o1, .ptr b o2, .ptr bN oN, .int .i32 bVal])
    hInit hdbg hlg hdisj proto_AMF_EncodeNamedBoolean ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_internal (fn := amfTU_fn_AMF_EncodeNamedBoolean) hd (hfns ▸ fn_AMF_EncodeNamedBoolean) hco
    (pushCallParams_ptr3_i32_exists (Or.inr ⟨b, o1, rfl⟩) (Or.inr ⟨b, o2, rfl⟩) (Or.inr ⟨bN, oN, rfl⟩))
    fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bOut, m2, hbOut, hnb2, hrdOut, hblkOut2, hne2, hpush1⟩ := pushCallParams_ptr_step_rw (el := .int .i8) (Or.inr ⟨b, o1, rfl⟩) hpush
  obtain ⟨bEnd, m3, hbEnd, hnb3, hrdEnd, hne3, hpush2⟩ := pushCallParams_ptr_step (el := .int .i8) (Or.inr ⟨b, o2, rfl⟩) hpush1
  obtain ⟨bNameP, m4, hbNameP, hnb4, hrdName, hne4, hpush3⟩ := pushCallParams_ptr_step (el := .const_ avalTy) (Or.inr ⟨bN, oN, rfl⟩) hpush2
  obtain ⟨bB, m5, hbB, hnb5, hrdB, hne5, hpush4⟩ := pushCallParams_i32_step hpush3
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m5 = m1 := by simpa [pushCallParams] using hpush4
  have hne12 : bOut ≠ bEnd := by rw [hbOut, hbEnd, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne13 : bOut ≠ bNameP := by rw [hbOut, hbNameP, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne14 : bOut ≠ bB := by rw [hbOut, hbB, hnb4, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne23 : bEnd ≠ bNameP := by rw [hbEnd, hbNameP, hnb3]; exact Nat.ne_of_lt (by omega)
  have hne24 : bEnd ≠ bB := by rw [hbEnd, hbB, hnb4, hnb3]; exact Nat.ne_of_lt (by omega)
  have hne34 : bNameP ≠ bB := by rw [hbNameP, hbB, hnb4]; exact Nat.ne_of_lt (by omega)
  have hm5Eq : ∀ x, (m.blocks x).isSome → m5.blocks x = m.blocks x := fun x hx => by
    have hlt : x < m.nextBlock := by
      cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
    exact (hne5 _ (by rw [hbB, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_lt_ne_add hlt 3)).trans
      ((hne4 _ (by rw [hbNameP, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2)).trans
        ((hne3 _ (by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1)).trans
          (hne2 _ (by rw [hbOut]; exact Nat.ne_of_lt hlt))))
  have hblksFresh : ∀ x ∈ [bB, bNameP, bEnd, bOut], m.nextBlock ≤ x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hbB, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_le_add_nat _ _
    · rw [hbNameP, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _
    · rw [hbEnd, hnb2]; exact blk_le_add_nat _ _
    · rw [hbOut]; exact Nat.le_refl _
  obtain ⟨blkO2, hbo2, hszO2, hpO2, halO2⟩ := hblkOut2
  have hbo5 : m5.blocks bOut = some blkO2 := (hne5 _ hne14).trans ((hne4 _ hne13).trans ((hne3 _ hne12).trans hbo2))
  have hrdOut5 : Sem.readVal prog.tags m5 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
    rw [readVal_of_block_eq' (hne5 _ hne14), readVal_of_block_eq' (hne4 _ hne13), readVal_of_block_eq' (hne3 _ hne12)]; exact hrdOut
  have hrdEnd5 : Sem.readVal prog.tags m5 bEnd 0 (.ptr (.int .i8)) = some (.ptr b o2) := by
    rw [readVal_of_block_eq' (hne5 _ hne24), readVal_of_block_eq' (hne4 _ hne23)]; exact hrdEnd
  have hrdName5 : Sem.readVal prog.tags m5 bNameP 0 (.ptr (.const_ avalTy)) = some (.ptr bN oN) := by
    rw [readVal_of_block_eq' (hne5 _ hne34)]; exact hrdName
  have hluNo : ∀ s, s ∉ ["bVal", "strName", "outend", "output"] →
      s ∉ allGlobalNames →
      (("bVal", bB, .int .i32) :: ("strName", bNameP, .ptr (.const_ avalTy)) ::
        ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
        (prog.fnStatics "AMF_EncodeNamedBoolean" ++ prog.globalEnv)).lookup s = none := by
    intro s hs1 hs2
    rw [hstat, List.nil_append, hgenv]
    have h1 : (s == "bVal") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    have h2 : (s == "strName") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    have h3 : (s == "outend") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    have h4 : (s == "output") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    simp only [List.lookup, h1, h2, h3, h4]; exact hno s hs2
  refine wpt_named_prefix (fnBody := amfTU_fn_AMF_EncodeNamedBoolean.body)
    hInit (by rfl) (by rfl) (by rfl) (hluNo "AMF_EncodeInt16" (by decide) (by decide))
    (hluNo "memcpy" (by decide) (by decide))
    (by rw [hnb5, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact blk_le_add_nat _ _)
    hm5Eq hb hperm ho1lo ho1hi ho2lo ho2hi hbN hinN hrdNLen' hnlenLo hcapN
    ⟨blkO2, hbo5, hszO2, hpO2, halO2⟩ hrdOut5 hrdEnd5 hrdName5
    (by simp) (by simp) (by simp) hblksFresh hne12 hne13 hwriteN' ?_ ?_
  · intro hlt
    rw [freeStack_nil_eq]
    refine ⟨⟨by simp only [Props.freeStack_nextBlock, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _, fun x hx _ => ?_⟩,
      Or.inl rfl, ⟨b, o1, o2, nlen, rfl, rfl, hrdNLen, Or.inr ⟨Int.lt_trans hlt (Int.lt_add_of_pos_right _ (by decide)), rfl⟩⟩⟩
    have hltX : x < m.nextBlock := by
      cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
    rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh x hm) hltX),
      freeStack_blocks_of_not_mem (by simp), hm5Eq x hx]
  · intro hroomN mP blkP bs os_ rawN hnbP hbP hszP hpP halP hbaP hrdOP hrdEndP hneP5 hnePm hbyP hbeP hrdValN hrawN hrawP
    have hBLive5 : (m5.blocks bB).isSome := blocks_isSome_of_readVal hrdB
    have hltB := C99.Proof.lt_nextBlock_of_some hb
    have hneB_B : b ≠ bB := Nat.ne_of_lt (Nat.lt_of_lt_of_le hltB (hblksFresh _ (by simp)))
    have hrdBP : Sem.readVal prog.tags mP bB 0 (.int .i32) = some (.int .i32 bVal) := by
      rw [readVal_of_block_eq' (hneP5 _ hBLive5 hneB_B.symm hne14.symm)]; exact hrdB
    have henumEB : enumConst? prog.tags "AMF_EncodeBoolean" = none := by rw [htags]; cbv
    have hprEB : prog.fnProtos "AMF_EncodeBoolean" =
        some (amfTU_fn_AMF_EncodeBoolean.retTy, amfTU_fn_AMF_EncodeBoolean.params.map (·.ty), false) :=
      hprotos ▸ proto_AMF_EncodeBoolean
    have h2n_64 : (Int64.ofInt (o1.toInt + 2 + nlen.toInt)).toInt = o1.toInt + 2 + nlen.toInt := by
      have : o1.toInt + 2 + nlen.toInt = ((o1.toInt.toNat + 2 + nlen.toInt.toNat : Nat) : Int) := by omega
      rw [this, int64_ofNat_toInt (by have := blk.sizeLt; omega)]
    -- `return AMF_EncodeBoolean(output, outend, bVal);`
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_fn (hluNo "AMF_EncodeBoolean" (by decide) (by decide)) henumEB hprEB ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdOP ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdEndP ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdBP ?_
    have hcoEB : coerceCallArgs mP (amfTU_fn_AMF_EncodeBoolean.params.map (·.ty)) false
        [(.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)), .ptr (.int .i8)), (.ptr b o2, .ptr (.int .i8)), (.int .i32 bVal, .int .i32)] =
        some [.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)), .ptr b o2, .int .i32 bVal] := by
      simp only [amfTU_fn_AMF_EncodeBoolean, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
        List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast, IntKind.signed, IntKind.bits,
        bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux,
        Option.some.injEq, List.cons.injEq, true_and, and_true]
      congr 1; exact BitVec.ofInt_toInt
    refine wpt_call_EncodeBoolean hInit rfl hcoEB (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
      (Or.inr (Or.inr ⟨b, Int64.ofInt (o1.toInt + 2 + nlen.toInt), o2, blkP, rfl, rfl, hbP, hpP,
        by rw [h2n_64]; omega, by rw [h2n_64, hszP]; omega, ho2lo, by rw [hszP]; exact ho2hi⟩)) ?_ ?_
    · intro hfail mF hnbF heqF
      refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inl rfl))
        (wpt_return_stop rfl (castVal_ptr_self (Or.inl rfl)) ?_)
      rw [freeStack_nil_eq]
      have hlt2 : o2.toInt < o1.toInt + 2 + nlen.toInt + 2 := by
        have := hfail b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)) o2 rfl rfl; rwa [h2n_64] at this
      refine ⟨⟨by simp only [Props.freeStack_nextBlock]; exact Nat.le_trans hnbP hnbF, fun x hx hna => ?_⟩,
        Or.inl rfl, ⟨b, o1, o2, nlen, rfl, rfl, hrdNLen, Or.inr ⟨hlt2, rfl⟩⟩⟩
      have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeNamedBoolean_contract, writes, PtrBlock])
      have hltX : x < m.nextBlock := by
        cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
      have hliveP : (mP.blocks x).isSome := by rw [hnePm x hx hxb]; exact hx
      rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh x hm) hltX),
        freeStack_blocks_of_not_mem (by simp), heqF x hliveP, hnePm x hx hxb]
    · intro b' o1' o2' blk' mF blkF hEq1 hEq2 hbP' _ _ hroomB _ hnbF hbF hszF _ _ heqF hbyF hboolF
      cases hEq1; cases hEq2; rw [hbP] at hbP'; cases hbP'
      rw [h2n_64] at hroomB
      have hretEq : Int64.ofInt ((Int64.ofInt (o1.toInt + 2 + nlen.toInt)).toInt + 2) =
          Int64.ofInt (o1.toInt + 2 + nlen.toInt + 2) := by rw [h2n_64]
      rw [hretEq]
      refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩))
        (wpt_return_stop rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ?_)
      rw [freeStack_nil_eq]
      have hbFF : ((mF.freeStack []).freeStack [bB, bNameP, bEnd, bOut]).blocks b = some blkF := by
        rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh b hm) hltB),
          freeStack_blocks_of_not_mem (by simp)]; exact hbF
      have h2_64 : (Int64.ofInt (o1.toInt + 2)).toInt = o1.toInt + 2 := int64_add_nat_toInt (k := 2) ho1lo (by omega) blk.sizeLt
      have hbeFF : BeBytes ((mF.freeStack []).freeStack [bB, bNameP, bEnd, bOut]) (.ptr b o1) 2 (nlen.toInt.toNat % 65536) :=
        beBytes_of_slice_eq hbF hbFF rfl (fun _ _ _ => rfl)
          (beBytes_of_slice_eq hbP hbF hszF (fun i hi1 hi2 => hbyF i (by rw [h2n_64]; omega)) hbeP)
      have hrawFF : ((mF.freeStack []).freeStack [bB, bNameP, bEnd, bOut]).readBytes b (Int64.ofInt (o1.toInt + 2)) nlen.toInt.toNat = some rawN := by
        rw [readBytes_of_slice_eq hbF hbFF rfl (fun _ _ _ => rfl),
          readBytes_of_slice_eq hbP hbF hszF (fun i hi1 hi2 => hbyF i (by rw [h2_64] at hi1 hi2; rw [h2n_64]; omega))]
        exact hrawP
      have hboolFF : ((mF.freeStack []).freeStack [bB, bNameP, bEnd, bOut]).readBytes b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)) 2 =
          some [.byte 1, .byte (if bVal == 0 then 0 else 1)] := by
        unfold Mem.readBytes at hboolF ⊢; rw [hbF] at hboolF; rw [hbFF]; exact hboolF
      have hrdValF : readField? prog.tags m (.ptr bN oN) "AVal" "av_val" = some (.ptr bs os_) := by
        simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind]; exact hrdValN
      have hbeq : (Int32.ofBitVec bVal == 0) = (bVal == 0) := by
        by_cases hb0 : bVal = 0
        · subst hb0; rfl
        · have hne : Int32.ofBitVec bVal ≠ 0 := fun h => hb0 (congrArg Int32.toBitVec h)
          change decide (Int32.ofBitVec bVal = 0) = decide (bVal = 0)
          rw [decide_eq_false hne, decide_eq_false hb0]
      refine ⟨⟨by simp only [Props.freeStack_nextBlock]; exact Nat.le_trans hnbP hnbF, fun x hx hna => ?_⟩,
        Or.inr ⟨_, _, rfl⟩, ⟨b, o1, o2, nlen, rfl, rfl, hrdNLen, Or.inl ⟨hroomB, rfl, hbeFF,
          ⟨bs, os_, rawN, hrdValF, hrawN, hrawFF⟩, by rwa [hbeq]⟩⟩⟩
      have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeNamedBoolean_contract, writes, PtrBlock])
      have hltX : x < m.nextBlock := by
        cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
      have hliveP : (mP.blocks x).isSome := by rw [hnePm x hx hxb]; exact hx
      rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh x hm) hltX),
        freeStack_blocks_of_not_mem (by simp), heqF x hliveP hxb, hnePm x hx hxb]

theorem encodeNamedNumber_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_EncodeNamedNumber_contract.paramTys.length)
    (hpre : AMF_EncodeNamedNumber_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_EncodeNamedNumber" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_EncodeNamedNumber_contract.retTy rv ∧
        AMF_EncodeNamedNumber_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_EncodeNamedNumber" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_EncodeNamedNumber" b ∨
          AMF_EncodeNamedNumber_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨output, outend, strName, dVal, rfl⟩ : ∃ a b c d, args = [a, b, c, d] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> first | exact ⟨a, b, c, d, rfl⟩ | cases hlen
  obtain ⟨⟨hdisjOut, b, o1, o2, blk, nlen, rfl, rfl, hb, hperm, ho1lo, ho1hi, ho2lo, ho2hi,
    ⟨⟨bN, oN, blkN, rfl, hbN, hinN, _⟩, hrdNLen, hnlenLo⟩, hcapN, hwriteN⟩, bits, rfl⟩ := hpre
  have htags := hInit.1; have hgenv := hInit.2.1; have hfns := hInit.2.2.1
  have hprotos := hInit.2.2.2.1; have hstat := hInit.2.2.2.2.1; have hno := hInit.2.2.2.2.2.2.1
  have hszA : sizeofTy prog.tags (.structTy "AVal") = 16 := by rw [htags]; exact sizeof_AVal
  rw [hszA] at hinN
  have hdisj : ∀ x, AMF_EncodeNamedNumber_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr b o1, .ptr b o2, .ptr bN oN, .int .u64 bits] x → ¬ LibGlobals os0.errnoBlk m0 x := by
    intro x hm
    simp only [AMF_EncodeNamedNumber_contract, writes, List.mem_singleton, exists_eq_left, PtrBlock, Option.some.injEq] at hm
    subst hm; exact hdisjOut b rfl
  have hco : coerceCallArgs m (amfTU_fn_AMF_EncodeNamedNumber.params.map (·.ty)) false
      [(.ptr b o1, .void), (.ptr b o2, .void), (.ptr bN oN, .void), (.int .u64 bits, .void)] =
      some [.ptr b o1, .ptr b o2, .ptr bN oN, .int .u64 bits] := by
    simp only [amfTU_fn_AMF_EncodeNamedNumber, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
      List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, bind, Option.bind, pure, Pure.pure,
      List.reverse, List.reverseAux, Option.some.injEq, List.cons.injEq, true_and, and_true]
    congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bits.isLt
  have hrdNLen' : Sem.readVal baseTags m bN (Int64.ofInt (oN.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 nlen) := by
    simp only [readField?, htags, field_AVal_len, bind, Option.bind] at hrdNLen; exact hrdNLen
  have hwriteN' : o1.toInt + 2 + nlen.toInt ≤ o2.toInt →
      AmfDisjRange (.ptr b o1) (2 + nlen.toInt.toNat) (.ptr bN oN) 16 ∧
      ∃ bs os_ blkS, Sem.readVal baseTags m bN oN (.ptr (.int .i8)) = some (.ptr bs os_) ∧
        m.blocks bs = some blkS ∧ Mem.inBounds blkS os_ nlen.toInt.toNat = true ∧
        AmfDisjRange (.ptr b o1) (2 + nlen.toInt.toNat) (.ptr bs os_) nlen.toInt.toNat := by
    intro hr; obtain ⟨hd1, bs, os_, blkS, hv, hbs, hinS, hd2⟩ := hwriteN hr
    simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind] at hv
    exact ⟨hd1, bs, os_, blkS, hv, hbs, hinS, hd2⟩
  refine amf_mem_bridge (allowed := AMF_EncodeNamedNumber_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr b o1, .ptr b o2, .ptr bN oN, .int .u64 bits])
    hInit hdbg hlg hdisj proto_AMF_EncodeNamedNumber ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_internal (fn := amfTU_fn_AMF_EncodeNamedNumber) hd (hfns ▸ fn_AMF_EncodeNamedNumber) hco
    (pushCallParams_ptr3_f64_exists (Or.inr ⟨b, o1, rfl⟩) (Or.inr ⟨b, o2, rfl⟩) (Or.inr ⟨bN, oN, rfl⟩))
    fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bOut, m2, hbOut, hnb2, hrdOut, hblkOut2, hne2, hpush1⟩ := pushCallParams_ptr_step_rw (el := .int .i8) (Or.inr ⟨b, o1, rfl⟩) hpush
  obtain ⟨bEnd, m3, hbEnd, hnb3, hrdEnd, hne3, hpush2⟩ := pushCallParams_ptr_step (el := .int .i8) (Or.inr ⟨b, o2, rfl⟩) hpush1
  obtain ⟨bNameP, m4, hbNameP, hnb4, hrdName, hne4, hpush3⟩ := pushCallParams_ptr_step (el := .const_ avalTy) (Or.inr ⟨bN, oN, rfl⟩) hpush2
  obtain ⟨bD, m5, hbD, hnb5, hrdD, _, _, hne5, hpush4⟩ := pushCallParams_f64_step hpush3
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m5 = m1 := by simpa [pushCallParams] using hpush4
  have hne12 : bOut ≠ bEnd := by rw [hbOut, hbEnd, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne13 : bOut ≠ bNameP := by rw [hbOut, hbNameP, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne14 : bOut ≠ bD := by rw [hbOut, hbD, hnb4, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne23 : bEnd ≠ bNameP := by rw [hbEnd, hbNameP, hnb3]; exact Nat.ne_of_lt (by omega)
  have hne24 : bEnd ≠ bD := by rw [hbEnd, hbD, hnb4, hnb3]; exact Nat.ne_of_lt (by omega)
  have hne34 : bNameP ≠ bD := by rw [hbNameP, hbD, hnb4]; exact Nat.ne_of_lt (by omega)
  have hm5Eq : ∀ x, (m.blocks x).isSome → m5.blocks x = m.blocks x := fun x hx => by
    have hlt : x < m.nextBlock := by
      cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
    exact (hne5 _ (by rw [hbD, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_lt_ne_add hlt 3)).trans
      ((hne4 _ (by rw [hbNameP, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2)).trans
        ((hne3 _ (by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1)).trans
          (hne2 _ (by rw [hbOut]; exact Nat.ne_of_lt hlt))))
  have hblksFresh : ∀ x ∈ [bD, bNameP, bEnd, bOut], m.nextBlock ≤ x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hbD, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_le_add_nat _ _
    · rw [hbNameP, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _
    · rw [hbEnd, hnb2]; exact blk_le_add_nat _ _
    · rw [hbOut]; exact Nat.le_refl _
  obtain ⟨blkO2, hbo2, hszO2, hpO2, halO2⟩ := hblkOut2
  have hbo5 : m5.blocks bOut = some blkO2 := (hne5 _ hne14).trans ((hne4 _ hne13).trans ((hne3 _ hne12).trans hbo2))
  have hrdOut5 : Sem.readVal prog.tags m5 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
    rw [readVal_of_block_eq' (hne5 _ hne14), readVal_of_block_eq' (hne4 _ hne13), readVal_of_block_eq' (hne3 _ hne12)]; exact hrdOut
  have hrdEnd5 : Sem.readVal prog.tags m5 bEnd 0 (.ptr (.int .i8)) = some (.ptr b o2) := by
    rw [readVal_of_block_eq' (hne5 _ hne24), readVal_of_block_eq' (hne4 _ hne23)]; exact hrdEnd
  have hrdName5 : Sem.readVal prog.tags m5 bNameP 0 (.ptr (.const_ avalTy)) = some (.ptr bN oN) := by
    rw [readVal_of_block_eq' (hne5 _ hne34)]; exact hrdName
  have hluNo : ∀ s, s ∉ ["dVal", "strName", "outend", "output"] →
      s ∉ allGlobalNames →
      (("dVal", bD, .flt .f64) :: ("strName", bNameP, .ptr (.const_ avalTy)) ::
        ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
        (prog.fnStatics "AMF_EncodeNamedNumber" ++ prog.globalEnv)).lookup s = none := by
    intro s hs1 hs2
    rw [hstat, List.nil_append, hgenv]
    have h1 : (s == "dVal") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    have h2 : (s == "strName") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    have h3 : (s == "outend") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    have h4 : (s == "output") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    simp only [List.lookup, h1, h2, h3, h4]; exact hno s hs2
  refine wpt_named_prefix (fnBody := amfTU_fn_AMF_EncodeNamedNumber.body)
    hInit (by rfl) (by rfl) (by rfl) (hluNo "AMF_EncodeInt16" (by decide) (by decide))
    (hluNo "memcpy" (by decide) (by decide))
    (by rw [hnb5, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact blk_le_add_nat _ _)
    hm5Eq hb hperm ho1lo ho1hi ho2lo ho2hi hbN hinN hrdNLen' hnlenLo hcapN
    ⟨blkO2, hbo5, hszO2, hpO2, halO2⟩ hrdOut5 hrdEnd5 hrdName5
    (by simp) (by simp) (by simp) hblksFresh hne12 hne13 hwriteN' ?_ ?_
  · intro hlt
    rw [freeStack_nil_eq]
    refine ⟨⟨by simp only [Props.freeStack_nextBlock, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _, fun x hx _ => ?_⟩,
      Or.inl rfl, ⟨b, o1, o2, nlen, bits, rfl, rfl, rfl, hrdNLen, Or.inr ⟨Int.lt_trans hlt (Int.lt_add_of_pos_right _ (by decide)), rfl⟩⟩⟩
    have hltX : x < m.nextBlock := by
      cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
    rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh x hm) hltX),
      freeStack_blocks_of_not_mem (by simp), hm5Eq x hx]
  · intro hroomN mP blkP bs os_ rawN hnbP hbP hszP hpP halP hbaP hrdOP hrdEndP hneP5 hnePm hbyP hbeP hrdValN hrawN hrawP
    have hDLive5 : (m5.blocks bD).isSome := blocks_isSome_of_readVal hrdD
    have hltB := C99.Proof.lt_nextBlock_of_some hb
    have hneB_D : b ≠ bD := Nat.ne_of_lt (Nat.lt_of_lt_of_le hltB (hblksFresh _ (by simp)))
    have hrdDP : Sem.readVal prog.tags mP bD 0 (.flt .f64) = some (.int .u64 bits) := by
      rw [readVal_of_block_eq' (hneP5 _ hDLive5 hneB_D.symm hne14.symm)]; exact hrdD
    have henumEN : enumConst? prog.tags "AMF_EncodeNumber" = none := by rw [htags]; cbv
    have hprEN : prog.fnProtos "AMF_EncodeNumber" =
        some (amfTU_fn_AMF_EncodeNumber.retTy, amfTU_fn_AMF_EncodeNumber.params.map (·.ty), false) :=
      hprotos ▸ proto_AMF_EncodeNumber
    have h2n_64 : (Int64.ofInt (o1.toInt + 2 + nlen.toInt)).toInt = o1.toInt + 2 + nlen.toInt := by
      have : o1.toInt + 2 + nlen.toInt = ((o1.toInt.toNat + 2 + nlen.toInt.toNat : Nat) : Int) := by omega
      rw [this, int64_ofNat_toInt (by have := blk.sizeLt; omega)]
    -- `return AMF_EncodeNumber(output, outend, dVal);`
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_fn (hluNo "AMF_EncodeNumber" (by decide) (by decide)) henumEN hprEN ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdOP ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdEndP ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdDP ?_
    have hcoEN : coerceCallArgs mP (amfTU_fn_AMF_EncodeNumber.params.map (·.ty)) false
        [(.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)), .ptr (.int .i8)), (.ptr b o2, .ptr (.int .i8)), (.int .u64 bits, .flt .f64)] =
        some [.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)), .ptr b o2, .int .u64 bits] := by
      simp only [amfTU_fn_AMF_EncodeNumber, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
        List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux,
        Option.some.injEq, List.cons.injEq, true_and, and_true]
      congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bits.isLt
    refine wpt_call_EncodeNumber hInit rfl hcoEN (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
      (Or.inr (Or.inr ⟨b, Int64.ofInt (o1.toInt + 2 + nlen.toInt), o2, blkP, rfl, rfl, hbP, hpP,
        by rw [h2n_64]; omega, by rw [h2n_64, hszP]; omega, ho2lo, by rw [hszP]; exact ho2hi⟩)) ?_ ?_
    · intro hfail mF hnbF heqF
      refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inl rfl))
        (wpt_return_stop rfl (castVal_ptr_self (Or.inl rfl)) ?_)
      rw [freeStack_nil_eq]
      have hlt9 : o2.toInt < o1.toInt + 2 + nlen.toInt + 9 := by
        have := hfail b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)) o2 rfl rfl; rwa [h2n_64] at this
      refine ⟨⟨by simp only [Props.freeStack_nextBlock]; exact Nat.le_trans hnbP hnbF, fun x hx hna => ?_⟩,
        Or.inl rfl, ⟨b, o1, o2, nlen, bits, rfl, rfl, rfl, hrdNLen, Or.inr ⟨hlt9, rfl⟩⟩⟩
      have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeNamedNumber_contract, writes, PtrBlock])
      have hltX : x < m.nextBlock := by
        cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
      have hliveP : (mP.blocks x).isSome := by rw [hnePm x hx hxb]; exact hx
      rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh x hm) hltX),
        freeStack_blocks_of_not_mem (by simp), heqF x hliveP, hnePm x hx hxb]
    · intro b' o1' o2' blk' mF blkF hEq1 hEq2 hbP' _ _ hroomN9 _ hnbF hbF hszF _ _ heqF hbyF htagF hbeNF
      cases hEq1; cases hEq2; rw [hbP] at hbP'; cases hbP'
      rw [h2n_64] at hroomN9
      have hretEq : Int64.ofInt ((Int64.ofInt (o1.toInt + 2 + nlen.toInt)).toInt + 9) =
          Int64.ofInt (o1.toInt + 2 + nlen.toInt + 9) := by rw [h2n_64]
      rw [hretEq]
      refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩))
        (wpt_return_stop rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ?_)
      rw [freeStack_nil_eq]
      have hbFF : ((mF.freeStack []).freeStack [bD, bNameP, bEnd, bOut]).blocks b = some blkF := by
        rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh b hm) hltB),
          freeStack_blocks_of_not_mem (by simp)]; exact hbF
      have h2_64 : (Int64.ofInt (o1.toInt + 2)).toInt = o1.toInt + 2 := int64_add_nat_toInt (k := 2) ho1lo (by omega) blk.sizeLt
      have hbeFF : BeBytes ((mF.freeStack []).freeStack [bD, bNameP, bEnd, bOut]) (.ptr b o1) 2 (nlen.toInt.toNat % 65536) :=
        beBytes_of_slice_eq hbF hbFF rfl (fun _ _ _ => rfl)
          (beBytes_of_slice_eq hbP hbF hszF (fun i hi1 hi2 => hbyF i (by rw [h2n_64]; omega)) hbeP)
      have hrawFF : ((mF.freeStack []).freeStack [bD, bNameP, bEnd, bOut]).readBytes b (Int64.ofInt (o1.toInt + 2)) nlen.toInt.toNat = some rawN := by
        rw [readBytes_of_slice_eq hbF hbFF rfl (fun _ _ _ => rfl),
          readBytes_of_slice_eq hbP hbF hszF (fun i hi1 hi2 => hbyF i (by rw [h2_64] at hi1 hi2; rw [h2n_64]; omega))]
        exact hrawP
      have htagFF : ((mF.freeStack []).freeStack [bD, bNameP, bEnd, bOut]).readBytes b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)) 1 =
          some [.byte 0] := by
        unfold Mem.readBytes at htagF ⊢; rw [hbF] at htagF; rw [hbFF]; exact htagF
      have hbeNFF : BeBytes ((mF.freeStack []).freeStack [bD, bNameP, bEnd, bOut])
          (.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt + 1))) 8 bits.toNat := by
        rw [h2n_64] at hbeNF
        exact beBytes_of_slice_eq hbF hbFF rfl (fun _ _ _ => rfl) hbeNF
      have hrdValF : readField? prog.tags m (.ptr bN oN) "AVal" "av_val" = some (.ptr bs os_) := by
        simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind]; exact hrdValN
      refine ⟨⟨by simp only [Props.freeStack_nextBlock]; exact Nat.le_trans hnbP hnbF, fun x hx hna => ?_⟩,
        Or.inr ⟨_, _, rfl⟩, ⟨b, o1, o2, nlen, bits, rfl, rfl, rfl, hrdNLen, Or.inl ⟨hroomN9, rfl, hbeFF,
          ⟨bs, os_, rawN, hrdValF, hrawN, hrawFF⟩, htagFF, hbeNFF⟩⟩⟩
      have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeNamedNumber_contract, writes, PtrBlock])
      have hltX : x < m.nextBlock := by
        cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
      have hliveP : (mP.blocks x).isSome := by rw [hnePm x hx hxb]; exact hx
      rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh x hm) hltX),
        freeStack_blocks_of_not_mem (by simp), heqF x hliveP hxb, hnePm x hx hxb]

theorem encodeNamedString_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_EncodeNamedString_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ AMF_EncodeNamedString_contract.paramTys.zip args → ValHasCTy ty v)
    (hpre : AMF_EncodeNamedString_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_EncodeNamedString" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_EncodeNamedString_contract.retTy rv ∧
        AMF_EncodeNamedString_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_EncodeNamedString" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_EncodeNamedString" b ∨
          AMF_EncodeNamedString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨output, outend, strName, strValue, rfl⟩ : ∃ a b c d, args = [a, b, c, d] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> first | exact ⟨a, b, c, d, rfl⟩ | cases hlen
  have hvVal : strValue = .null ∨ ∃ bV oV, strValue = .ptr bV oV := by
    simpa [ValHasCTy, CTy.unqual] using htyped _ _ (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨⟨hdisjOut, b, o1, o2, blk, nlen, rfl, rfl, hb, hperm, ho1lo, ho1hi, ho2lo, ho2hi,
    ⟨⟨bN, oN, blkN, rfl, hbN, hinN, _⟩, hrdNLen, hnlenLo⟩, hcapN, hwriteN⟩, hvalPreAll⟩ := hpre
  have htags := hInit.1; have hgenv := hInit.2.1; have hfns := hInit.2.2.1
  have hprotos := hInit.2.2.2.1; have hstat := hInit.2.2.2.2.1; have hno := hInit.2.2.2.2.2.2.1
  have hszA : sizeofTy prog.tags (.structTy "AVal") = 16 := by rw [htags]; exact sizeof_AVal
  rw [hszA] at hinN
  have hdisj : ∀ x, AMF_EncodeNamedString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr b o1, .ptr b o2, .ptr bN oN, strValue] x → ¬ LibGlobals os0.errnoBlk m0 x := by
    intro x hm
    simp only [AMF_EncodeNamedString_contract, writes, List.mem_singleton, exists_eq_left, PtrBlock, Option.some.injEq] at hm
    subst hm; exact hdisjOut b rfl
  have hco : coerceCallArgs m (amfTU_fn_AMF_EncodeNamedString.params.map (·.ty)) false
      [(.ptr b o1, .void), (.ptr b o2, .void), (.ptr bN oN, .void), (strValue, .void)] =
      some [.ptr b o1, .ptr b o2, .ptr bN oN, strValue] := by
    rcases hvVal with rfl | ⟨bV, oV, rfl⟩ <;>
      simp only [amfTU_fn_AMF_EncodeNamedString, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
        List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux]
  have hrdNLen' : Sem.readVal baseTags m bN (Int64.ofInt (oN.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 nlen) := by
    simp only [readField?, htags, field_AVal_len, bind, Option.bind] at hrdNLen; exact hrdNLen
  have hwriteN' : o1.toInt + 2 + nlen.toInt ≤ o2.toInt →
      AmfDisjRange (.ptr b o1) (2 + nlen.toInt.toNat) (.ptr bN oN) 16 ∧
      ∃ bs os_ blkS, Sem.readVal baseTags m bN oN (.ptr (.int .i8)) = some (.ptr bs os_) ∧
        m.blocks bs = some blkS ∧ Mem.inBounds blkS os_ nlen.toInt.toNat = true ∧
        AmfDisjRange (.ptr b o1) (2 + nlen.toInt.toNat) (.ptr bs os_) nlen.toInt.toNat := by
    intro hr; obtain ⟨hd1, bs, os_, blkS, hv, hbs, hinS, hd2⟩ := hwriteN hr
    simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind] at hv
    exact ⟨hd1, bs, os_, blkS, hv, hbs, hinS, hd2⟩
  refine amf_mem_bridge (allowed := AMF_EncodeNamedString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr b o1, .ptr b o2, .ptr bN oN, strValue])
    hInit hdbg hlg hdisj proto_AMF_EncodeNamedString ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_internal (fn := amfTU_fn_AMF_EncodeNamedString) hd (hfns ▸ fn_AMF_EncodeNamedString) hco
    (pushCallParams_ptr4_exists (Or.inr ⟨b, o1, rfl⟩) (Or.inr ⟨b, o2, rfl⟩) (Or.inr ⟨bN, oN, rfl⟩) hvVal)
    fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bOut, m2, hbOut, hnb2, hrdOut, hblkOut2, hne2, hpush1⟩ := pushCallParams_ptr_step_rw (el := .int .i8) (Or.inr ⟨b, o1, rfl⟩) hpush
  obtain ⟨bEnd, m3, hbEnd, hnb3, hrdEnd, hne3, hpush2⟩ := pushCallParams_ptr_step (el := .int .i8) (Or.inr ⟨b, o2, rfl⟩) hpush1
  obtain ⟨bNameP, m4, hbNameP, hnb4, hrdName, hne4, hpush3⟩ := pushCallParams_ptr_step (el := .const_ avalTy) (Or.inr ⟨bN, oN, rfl⟩) hpush2
  obtain ⟨bValP, m5, hbValP, hnb5, hrdValP, hne5, hpush4⟩ := pushCallParams_ptr_step (el := .const_ avalTy) hvVal hpush3
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m5 = m1 := by simpa [pushCallParams] using hpush4
  have hne12 : bOut ≠ bEnd := by rw [hbOut, hbEnd, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne13 : bOut ≠ bNameP := by rw [hbOut, hbNameP, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne14 : bOut ≠ bValP := by rw [hbOut, hbValP, hnb4, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne23 : bEnd ≠ bNameP := by rw [hbEnd, hbNameP, hnb3]; exact Nat.ne_of_lt (by omega)
  have hne24 : bEnd ≠ bValP := by rw [hbEnd, hbValP, hnb4, hnb3]; exact Nat.ne_of_lt (by omega)
  have hne34 : bNameP ≠ bValP := by rw [hbNameP, hbValP, hnb4]; exact Nat.ne_of_lt (by omega)
  have hm5Eq : ∀ x, (m.blocks x).isSome → m5.blocks x = m.blocks x := fun x hx => by
    have hlt : x < m.nextBlock := by
      cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
    exact (hne5 _ (by rw [hbValP, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_lt_ne_add hlt 3)).trans
      ((hne4 _ (by rw [hbNameP, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2)).trans
        ((hne3 _ (by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1)).trans
          (hne2 _ (by rw [hbOut]; exact Nat.ne_of_lt hlt))))
  have hblksFresh : ∀ x ∈ [bValP, bNameP, bEnd, bOut], m.nextBlock ≤ x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hbValP, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_le_add_nat _ _
    · rw [hbNameP, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _
    · rw [hbEnd, hnb2]; exact blk_le_add_nat _ _
    · rw [hbOut]; exact Nat.le_refl _
  obtain ⟨blkO2, hbo2, hszO2, hpO2, halO2⟩ := hblkOut2
  have hbo5 : m5.blocks bOut = some blkO2 := (hne5 _ hne14).trans ((hne4 _ hne13).trans ((hne3 _ hne12).trans hbo2))
  have hrdOut5 : Sem.readVal prog.tags m5 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
    rw [readVal_of_block_eq' (hne5 _ hne14), readVal_of_block_eq' (hne4 _ hne13), readVal_of_block_eq' (hne3 _ hne12)]; exact hrdOut
  have hrdEnd5 : Sem.readVal prog.tags m5 bEnd 0 (.ptr (.int .i8)) = some (.ptr b o2) := by
    rw [readVal_of_block_eq' (hne5 _ hne24), readVal_of_block_eq' (hne4 _ hne23)]; exact hrdEnd
  have hrdName5 : Sem.readVal prog.tags m5 bNameP 0 (.ptr (.const_ avalTy)) = some (.ptr bN oN) := by
    rw [readVal_of_block_eq' (hne5 _ hne34)]; exact hrdName
  have hluNo : ∀ s, s ∉ ["strValue", "strName", "outend", "output"] →
      s ∉ allGlobalNames →
      (("strValue", bValP, .ptr (.const_ avalTy)) :: ("strName", bNameP, .ptr (.const_ avalTy)) ::
        ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
        (prog.fnStatics "AMF_EncodeNamedString" ++ prog.globalEnv)).lookup s = none := by
    intro s hs1 hs2
    rw [hstat, List.nil_append, hgenv]
    have h1 : (s == "strValue") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    have h2 : (s == "strName") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    have h3 : (s == "outend") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    have h4 : (s == "output") = false := beq_false_of_ne (fun h => hs1 (by simp [h]))
    simp only [List.lookup, h1, h2, h3, h4]; exact hno s hs2
  refine wpt_named_prefix (fnBody := amfTU_fn_AMF_EncodeNamedString.body)
    hInit (by rfl) (by rfl) (by rfl) (hluNo "AMF_EncodeInt16" (by decide) (by decide))
    (hluNo "memcpy" (by decide) (by decide))
    (by rw [hnb5, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact blk_le_add_nat _ _)
    hm5Eq hb hperm ho1lo ho1hi ho2lo ho2hi hbN hinN hrdNLen' hnlenLo hcapN
    ⟨blkO2, hbo5, hszO2, hpO2, halO2⟩ hrdOut5 hrdEnd5 hrdName5
    (by simp) (by simp) (by simp) hblksFresh hne12 hne13 hwriteN' ?_ ?_
  · intro hlt
    rw [freeStack_nil_eq]
    refine ⟨⟨by simp only [Props.freeStack_nextBlock, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _, fun x hx _ => ?_⟩,
      Or.inl rfl, ⟨b, o1, o2, nlen, rfl, rfl, hrdNLen, Or.inl ⟨hlt, rfl⟩⟩⟩
    have hltX : x < m.nextBlock := by
      cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
    rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh x hm) hltX),
      freeStack_blocks_of_not_mem (by simp), hm5Eq x hx]
  · intro hroomN mP blkP bs os_ rawN hnbP hbP hszP hpP halP hbaP hrdOP hrdEndP hneP5 hnePm hbyP hbeP hrdValN hrawN hrawP
    obtain ⟨hdisjV, _, b', o1', o2', blk', vlen, hEq1, hEq2, hb', _, _, _, _, _,
      ⟨⟨bV, oV, blkV, rfl, hbV, hinV, _⟩, hrdVLen, hvlenLo⟩, hcapV, hwriteV⟩ :=
      hvalPreAll b o1 o2 nlen rfl rfl hrdNLen hroomN
    cases hEq1; cases hEq2; rw [hb] at hb'; cases hb'
    rw [hszA] at hinV
    have h2n_64 : (Int64.ofInt (o1.toInt + 2 + nlen.toInt)).toInt = o1.toInt + 2 + nlen.toInt := by
      have : o1.toInt + 2 + nlen.toInt = ((o1.toInt.toNat + 2 + nlen.toInt.toNat : Nat) : Int) := by omega
      rw [this, int64_ofNat_toInt (by have := blk.sizeLt; omega)]
    have hVLive5 : (m5.blocks bValP).isSome := blocks_isSome_of_readVal hrdValP
    have hltB := C99.Proof.lt_nextBlock_of_some hb
    have hneB_V : b ≠ bValP := Nat.ne_of_lt (Nat.lt_of_lt_of_le hltB (hblksFresh _ (by simp)))
    have hrdValPP : Sem.readVal prog.tags mP bValP 0 (.ptr (.const_ avalTy)) = some (.ptr bV oV) := by
      rw [readVal_of_block_eq' (hneP5 _ hVLive5 hneB_V.symm hne14.symm)]; exact hrdValP
    have hrdVLen0 : Sem.readVal baseTags m bV (Int64.ofInt (oV.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 vlen) := by
      simp only [readField?, htags, field_AVal_len, bind, Option.bind] at hrdVLen; exact hrdVLen
    obtain ⟨hrdVValEq, hrdVLenEq⟩ :=
      readAVal_pres_of_disj hb hbP hszP hbaP hnePm (fun i hi => hbyP i (by rwa [← Nat.add_assoc] at hi)) hbV hinV hdisjV ho1lo
    have hrdVLenP : Sem.readVal baseTags mP bV (Int64.ofInt (oV.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 vlen) :=
      hrdVLenEq.trans hrdVLen0
    obtain ⟨blkVP, hbVP, hinVP⟩ : ∃ blkVP, mP.blocks bV = some blkVP ∧ Mem.inBounds blkVP oV 16 = true := by
      by_cases hvb : bV = b
      · subst hvb; rw [hb] at hbV; cases hbV; exact ⟨blkP, hbP, by rw [Mem.inBounds, hszP]; exact hinV⟩
      · exact ⟨blkV, (hnePm bV (by rw [hbV]; rfl) hvb).trans hbV, hinV⟩
    have hwriteVP : (Int64.ofInt (o1.toInt + 2 + nlen.toInt)).toInt + 5 + vlen.toInt ≤ o2.toInt →
        let hdr : Nat := if vlen.toInt < 65536 then 3 else 5
        AmfDisjRange (.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt))) (hdr + vlen.toInt.toNat) (.ptr bV oV) 16 ∧
        ∃ bvs ovs blkVS,
          Sem.readVal baseTags mP bV oV (.ptr (.int .i8)) = some (.ptr bvs ovs) ∧
          mP.blocks bvs = some blkVS ∧ Mem.inBounds blkVS ovs vlen.toInt.toNat = true ∧
          AmfDisjRange (.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt))) (hdr + vlen.toInt.toNat) (.ptr bvs ovs) vlen.toInt.toNat := by
      intro hroomV
      obtain ⟨hd1, bvs, ovs, blkVS, hv, hbvs, hinVS, hd2⟩ := hwriteV hroomV
      simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind] at hv
      obtain ⟨blkVSP, hbvsP, hinVSP⟩ : ∃ blkVSP, mP.blocks bvs = some blkVSP ∧ Mem.inBounds blkVSP ovs vlen.toInt.toNat = true := by
        by_cases hsb : bvs = b
        · subst hsb; rw [hb] at hbvs; cases hbvs; exact ⟨blkP, hbP, by rw [Mem.inBounds, hszP]; exact hinVS⟩
        · exact ⟨blkVS, (hnePm bvs (by rw [hbvs]; rfl) hsb).trans hbvs, hinVS⟩
      exact ⟨hd1, bvs, ovs, blkVSP, hrdVValEq.trans hv, hbvsP, hinVSP, hd2⟩
    have henumES : enumConst? prog.tags "AMF_EncodeString" = none := by rw [htags]; cbv
    have hprES : prog.fnProtos "AMF_EncodeString" =
        some (amfTU_fn_AMF_EncodeString.retTy, amfTU_fn_AMF_EncodeString.params.map (·.ty), false) :=
      hprotos ▸ proto_AMF_EncodeString
    -- `return AMF_EncodeString(output, outend, strValue);`
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_fn (hluNo "AMF_EncodeString" (by decide) (by decide)) henumES hprES ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdOP ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdEndP ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_rval (by rfl) trivial rfl hrdValPP ?_
    have hcoES : coerceCallArgs mP (amfTU_fn_AMF_EncodeString.params.map (·.ty)) false
        [(.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)), .ptr (.int .i8)), (.ptr b o2, .ptr (.int .i8)), (.ptr bV oV, .ptr (.const_ avalTy))] =
        some [.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)), .ptr b o2, .ptr bV oV] := by
      simp [amfTU_fn_AMF_EncodeString, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
    refine wpt_call_EncodeString hInit rfl hcoES hbP hpP
      (by rw [h2n_64]; omega) (by rw [h2n_64, hszP]; omega) ho2lo (by rw [hszP]; exact ho2hi)
      hbVP hinVP hrdVLenP hvlenLo (by rwa [hszP]) hwriteVP ?_ ?_
    · intro hfail mF hnbF heqF
      rw [h2n_64] at hfail
      refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inl rfl))
        (wpt_return_stop rfl (castVal_ptr_self (Or.inl rfl)) ?_)
      rw [freeStack_nil_eq]
      have hbFF : ((mF.freeStack []).freeStack [bValP, bNameP, bEnd, bOut]).blocks b = some blkP := by
        rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh b hm) hltB),
          freeStack_blocks_of_not_mem (by simp), heqF b (by rw [hbP]; rfl)]; exact hbP
      have hbeFF : BeBytes ((mF.freeStack []).freeStack [bValP, bNameP, bEnd, bOut]) (.ptr b o1) 2 (nlen.toInt.toNat % 65536) :=
        beBytes_of_slice_eq hbP hbFF rfl (fun _ _ _ => rfl) hbeP
      have hrawFF : ((mF.freeStack []).freeStack [bValP, bNameP, bEnd, bOut]).readBytes b (Int64.ofInt (o1.toInt + 2)) nlen.toInt.toNat = some rawN := by
        unfold Mem.readBytes at hrawP ⊢; rw [hbP] at hrawP; rw [hbFF]; exact hrawP
      have hrdValF : readField? prog.tags m (.ptr bN oN) "AVal" "av_val" = some (.ptr bs os_) := by
        simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind]; exact hrdValN
      refine ⟨⟨by simp only [Props.freeStack_nextBlock]; exact Nat.le_trans hnbP hnbF, fun x hx hna => ?_⟩,
        Or.inl rfl, ⟨b, o1, o2, nlen, rfl, rfl, hrdNLen, Or.inr ⟨hroomN, hbeFF,
          ⟨bs, os_, rawN, hrdValF, hrawN, hrawFF⟩, vlen, hrdVLen, Or.inl ⟨hfail, rfl⟩⟩⟩⟩
      have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeNamedString_contract, writes, PtrBlock])
      have hltX : x < m.nextBlock := by
        cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
      have hliveP : (mP.blocks x).isSome := by rw [hnePm x hx hxb]; exact hx
      rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh x hm) hltX),
        freeStack_blocks_of_not_mem (by simp), heqF x hliveP, hnePm x hx hxb]
    · intro hroomV mF blkF bvs ovs rawV hnbF hbF hszF _ _ _ heqF hbyF htagF hbeVF hrdVValP hrawVP hrawVF
      rw [h2n_64] at hroomV
      let hdr : Nat := if vlen.toInt < 65536 then 3 else 5
      have hhdrCastV : (hdr : Int) = if vlen.toInt < 65536 then 3 else 5 := by dsimp only [hdr]; split <;> rfl
      have hretEq : Int64.ofInt ((Int64.ofInt (o1.toInt + 2 + nlen.toInt)).toInt +
            (if vlen.toInt < 65536 then 3 else 5) + vlen.toInt) =
          Int64.ofInt (o1.toInt + 2 + nlen.toInt + hdr + vlen.toInt) := by rw [h2n_64, hhdrCastV]
      rw [hretEq]
      refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩))
        (wpt_return_stop rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ?_)
      rw [freeStack_nil_eq]
      have hbFF : ((mF.freeStack []).freeStack [bValP, bNameP, bEnd, bOut]).blocks b = some blkF := by
        rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh b hm) hltB),
          freeStack_blocks_of_not_mem (by simp)]; exact hbF
      have h2_64 : (Int64.ofInt (o1.toInt + 2)).toInt = o1.toInt + 2 := int64_add_nat_toInt (k := 2) ho1lo (by omega) blk.sizeLt
      have hbeFF : BeBytes ((mF.freeStack []).freeStack [bValP, bNameP, bEnd, bOut]) (.ptr b o1) 2 (nlen.toInt.toNat % 65536) :=
        beBytes_of_slice_eq hbF hbFF rfl (fun _ _ _ => rfl)
          (beBytes_of_slice_eq hbP hbF hszF (fun i hi1 hi2 => hbyF i (by rw [h2n_64]; omega)) hbeP)
      have hrawFF : ((mF.freeStack []).freeStack [bValP, bNameP, bEnd, bOut]).readBytes b (Int64.ofInt (o1.toInt + 2)) nlen.toInt.toNat = some rawN := by
        rw [readBytes_of_slice_eq hbF hbFF rfl (fun _ _ _ => rfl),
          readBytes_of_slice_eq hbP hbF hszF (fun i hi1 hi2 => hbyF i (by rw [h2_64] at hi1 hi2; rw [h2n_64]; omega))]
        exact hrawP
      have htagFF : ((mF.freeStack []).freeStack [bValP, bNameP, bEnd, bOut]).readBytes b (Int64.ofInt (o1.toInt + 2 + nlen.toInt)) 1 =
          some [.byte (if vlen.toInt < 65536 then 2 else 12)] := by
        unfold Mem.readBytes at htagF ⊢; rw [hbF] at htagF; rw [hbFF]; exact htagF
      have hbeVFF : BeBytes ((mF.freeStack []).freeStack [bValP, bNameP, bEnd, bOut])
          (.ptr b (Int64.ofInt (o1.toInt + 2 + nlen.toInt + 1))) (hdr - 1) vlen.toInt.toNat := by
        rw [h2n_64] at hbeVF
        exact beBytes_of_slice_eq hbF hbFF rfl (fun _ _ _ => rfl) hbeVF
      have hrawVFF : ((mF.freeStack []).freeStack [bValP, bNameP, bEnd, bOut]).readBytes b
          (Int64.ofInt (o1.toInt + 2 + nlen.toInt + hdr)) vlen.toInt.toNat = some rawV := by
        rw [h2n_64, ← hhdrCastV] at hrawVF
        unfold Mem.readBytes at hrawVF ⊢; rw [hbF] at hrawVF; rw [hbFF]; exact hrawVF
      have hrdValF : readField? prog.tags m (.ptr bN oN) "AVal" "av_val" = some (.ptr bs os_) := by
        simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind]; exact hrdValN
      have hrdVVal0 : Sem.readVal baseTags m bV oV (.ptr (.int .i8)) = some (.ptr bvs ovs) :=
        hrdVValEq.symm.trans hrdVValP
      have hrdVValF : readField? prog.tags m (.ptr bV oV) "AVal" "av_val" = some (.ptr bvs ovs) := by
        simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind]; exact hrdVVal0
      have hlenRawV : rawV.length = vlen.toInt.toNat := by
        unfold Mem.readBytes at hrawVP
        cases hmb : mP.blocks bvs with
        | none => rw [hmb] at hrawVP; cases hrawVP
        | some blkVS =>
          rw [hmb] at hrawVP; simp only [bind, Option.bind, pure, Pure.pure] at hrawVP
          cases hin : Mem.inBounds blkVS ovs vlen.toInt.toNat with
          | false => simp [hin, guard] at hrawVP
          | true => simp only [hin, guard_true, Option.some.injEq] at hrawVP; rw [← hrawVP]; simp
      have hrawVOrig : AmfDisjRange (.ptr b o1) (2 + nlen.toInt.toNat) (.ptr bvs ovs) vlen.toInt.toNat →
          m.readBytes bvs ovs vlen.toInt.toNat = some rawV := by
        intro hdisjVS
        obtain ⟨_, bvs', ovs', blkVS0, hv0, hbvs0, hinVS0, _⟩ := hwriteV (by
          change (Int64.ofInt (o1.toInt + 2 + nlen.toInt)).toInt + 5 + vlen.toInt ≤ o2.toInt
          rw [h2n_64]; exact hroomV)
        simp only [readField?, htags, field_AVal_val, Props.int64_ofInt_add_zero, bind, Option.bind] at hv0
        rw [hrdVVal0] at hv0; cases hv0
        have hloVS : 0 ≤ ovs.toInt := (inBounds_iff.mp hinVS0).1
        rw [← readBytes_pres_of_disj hb hbP hszP hnePm (fun i hi => hbyP i (by rwa [← Nat.add_assoc] at hi)) hdisjVS ho1lo hloVS (by rw [hbvs0]; rfl)]
        exact hrawVP
      refine ⟨⟨by simp only [Props.freeStack_nextBlock]; exact Nat.le_trans hnbP hnbF, fun x hx hna => ?_⟩,
        Or.inr ⟨_, _, rfl⟩, ⟨b, o1, o2, nlen, rfl, rfl, hrdNLen, Or.inr ⟨hroomN, hbeFF,
          ⟨bs, os_, rawN, hrdValF, hrawN, hrawFF⟩, vlen, hrdVLen, Or.inr ⟨hroomV, rfl, htagFF, hbeVFF,
            bvs, ovs, rawV, hrdVValF, hlenRawV, hrawVFF, hrawVOrig⟩⟩⟩⟩
      have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeNamedString_contract, writes, PtrBlock])
      have hltX : x < m.nextBlock := by
        cases hmx : m.blocks x with | none => rw [hmx] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmx
      have hliveP : (mP.blocks x).isSome := by rw [hnePm x hx hxb]; exact hx
      rw [freeStack_blocks_of_not_mem (fun hm => Nat.not_lt.mpr (hblksFresh x hm) hltX),
        freeStack_blocks_of_not_mem (by simp), heqF x hliveP hxb, hnePm x hx hxb]

end Rtmpdump.Proof.Amf.StringsAndLookup

