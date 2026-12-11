import Logic.WP.Call

/-!
# Calls of external functions (`Logic.WP.Ext`)

One rule, `wpA_call_ext`, for every external function: it takes the description of the function
as a `c99ExtValid (extRel ext) name S` fact — the form in which `Logic.Soundness.LibcSound`
proves the model of each libc function — and turns it into a step of the weakest precondition.
No per-function rule is proved in this layer; `Logic.Libc` lists the facts for `Libc.call`.

`S.pre` and `S.post` are assertions over heaplets, used through `lift`. That the result fits the
destination local is a side condition on `S.post` (`hdst`), because the step needs it before the
postcondition is handed to the proof.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (AbsVal AbsEnv castLocal FnSummary)

local stepindex Nat

theorem stepStmt_call_ext_ok {prog : Program} {ext : ExtFn} {o : Oracle} {fr : Frame}
    {rest : List Frame} {g : GlobalAddrEnv} {m : Mem} {os : OSState} {dst? : Option String}
    {callee : Expr} {args : List Expr} {sym : SymRef} {rty : CTy} {ptys : List CTy} {va : Bool}
    {argVals coerced : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hcal : Eval.evalExpr prog fr.locals fr.addrLocals g m callee =
      some (.fnPtr sym (.fnPtr rty ptys va)))
    (hargs : Eval.evalExprList prog fr.locals fr.addrLocals g m args = some argVals)
    (hnfn : prog.findFn? sym = none)
    (hco : Eval.coerceArgs ptys va argVals = some coerced)
    (hnva : isVaBuiltin sym.name = false)
    (hout : ext o sym.name coerced m os = .ok rv m' os') :
    stepStmt prog ext o (.call dst? callee args) fr rest g m os =
      match dst? with
      | none => .running .skip (fr :: rest) g m' (os.sealSig (isSigExt sym.name) os')
      | some d =>
        match Eval.setLocalTyped fr.localTys fr.locals d rv with
        | some loc' =>
          .running .skip ({ fr with locals := loc' } :: rest) g m'
            (os.sealSig (isSigExt sym.name) os')
        | none => .ub := by
  simp only [stepStmt, hcal, hargs, hnfn, CTy.unqual, hco, hnva, hout, ExtOutcome.sealSig,
    applyExtOutcome, Bool.false_eq_true, ↓reduceIte]
  cases dst? <;> rfl

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

variable {K k : List ContItem} {c : Frame} {tysL : List (String × CTy)} {env : AbsEnv}
  {blks : List BlockId} {Q : Stmt → Frame → IProp GF}

/-- **Call of an external function** described by `S`. -/
theorem wpA_call_ext {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {argVals : List AbsVal} (S : FnSummary Heaplet)
    (hnfn : prog.findFn? sym = none)
    (hext : c99ExtValid (extRel ext) sym.name S)
    (hlen : if va then ptys.length ≤ argVals.length else argVals.length = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hdst : ∀ rv h', S.post argVals rv h' → ∃ env', bindRet tysL env dst? rv = some env') :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args argVals) ∧
      (lift (S.pre argVals) ∗ ▷ (∀ rv env', ⌜bindRet tysL env dst? rv = some env'⌝ -∗
        lift (S.post argVals rv) -∗ wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  unfold wpA wpC evalA evalListA
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  iapply wp_step_frag
    (fun σ =>
      (∀ loc addr, EnvAgree env loc → AddrEnvAgree env addr →
        ∃ sv, Eval.evalExpr prog loc addr σ.g σ.m callee = some sv ∧
          toAbsVal sv = some (.fnPtr sym (.fnPtr rty ptys va))) ∧
      (∀ loc addr, EnvAgree env loc → AddrEnvAgree env addr →
        ∃ svs, Eval.evalExprList prog loc addr σ.g σ.m args = some svs ∧
          svs.mapM toAbsVal = some argVals))
    (S.pre argVals)
    (fun e' h' => ∃ (av : AbsVal) (env' : AbsEnv) (loc' : LocalEnv),
      bindRet tysL env dst? av = some env' ∧ S.post argVals av h' ∧
      e' = .run .skip ({ mkFrame c loc' addr tys sblks with rest := k ++ K } :: rest) ∧
      LocalsAre tysL env' blks loc' addr tys sblks)
    (by
      intro o σ h F ⟨hcal, hargsE⟩ hP hop
      obtain ⟨svC, hevC, htoC⟩ := hcal loc addr hl.vals hl.addrs
      obtain ⟨sargs, hevA, hmapA⟩ := hargsE loc addr hl.vals hl.addrs
      cases toAbsVal_fnPtr htoC
      have hlenSA : sargs.length = argVals.length := mapM_length hmapA
      obtain ⟨coerced, hco, hmapC⟩ := coerceArgs_gen_sound (ptys := ptys) (va := va)
        (by rw [hlenSA]; exact hlen) hmapA hcast
      obtain ⟨hnva, hsigTbl, hbody⟩ := hext
      obtain ⟨_, hall⟩ := hbody σ.g coerced argVals h F σ.m σ.os hmapC hP hop.1 hop.2.1
      obtain ⟨rv, av, h', m', os', hout, hto, hpost, hc', hh', hsd, _, hroPres, herrnoEq⟩ :=
        hall (ext o sym.name coerced σ.m σ.os) ⟨o, rfl⟩
      obtain ⟨env', hb⟩ := hdst av h' hpost
      obtain ⟨loc', hl', hbindEq⟩ := bindRet_sound hl hto hb
      refine ⟨_, ⟨σ.g, m', σ.os.sealSig (isSigExt sym.name) os'⟩, h', ?_,
        ⟨hc', hh',
          noSig_sealSig hop.2.2.1 fun hs =>
            hsigTbl hs coerced argVals h σ.m σ.os rv m' os' hmapC hP ⟨o, hout⟩ hop.2.2.1.1,
          (fun bs hbs => let ⟨b', hro⟩ := hop.2.2.2.1 bs hbs; ⟨b', hroPres b' bs hro⟩),
          herrnoEq.trans hop.2.2.2.2⟩,
        Nat.le_of_eq hsd.symm, av, env', loc', hb, hpost, rfl, hl'⟩
      rw [(stepStmt_call_ext_ok hevC hevA hnfn hco hnva hout).trans
        (hbindEq c (k ++ K) rest σ.g m' _)]
      rfl)
  isplit
  · icases H with ⟨H, -⟩
    iapply reads_and $$ H
  · icases H with ⟨-, ⟨Hpre, H⟩⟩
    isplitl [Hpre]
    · iexact Hpre
    iintro !> %e' %h' %hp Hf
    obtain ⟨av, env', loc', hb, hpost, rfl, hl'⟩ := hp
    iapply H $$ %av %env' %hb [Hf] %loc' %addr %tys %sblks %hl' %rest %Φ Hk
    unfold lift
    iexists h'; iframe; ipureintro; exact hpost

/-! ## Direct Iris external-call rules (`DirectExtValid`)

Allows external functions (especially `errno`-touching POSIX syscalls and read-only string
primitives) to be specified directly in terms of `os.errnoBlk`, `Reads` state facts `φ`, and
heaplet predicates `P` / `Post`, without threading them through `Logic.Interface.LibcAxioms`. -/

/-- Direct step soundness for an external function `name` in `ext`. -/
def DirectExtValid (ext : ExtFn) (name : String)
    (argVals : List AbsVal) (φ : Mem → OSState → Prop)
    (P : BlockId → Heaplet → Prop) (Post : BlockId → AbsVal → Heaplet → Prop) : Prop :=
  isVaBuiltin name = false ∧
  ∀ (o : Oracle) (g : GlobalAddrEnv) (m : Mem) (os : OSState) (coerced : List Val)
    (h F : Heaplet),
    coerced.mapM toAbsVal = some argVals →
    φ m os →
    P os.errnoBlk h →
    Heaplet.compat h F →
    Heaplet.Holds g m (Heaplet.op h F) →
    NoSig os →
    ∃ (rv : Val) (av : AbsVal) (h' : Heaplet) (m' : Mem) (os' : OSState),
      ext o name coerced m os = .ok rv m' os' ∧
      toAbsVal rv = some av ∧
      Post os.errnoBlk av h' ∧
      Heaplet.compat h' F ∧
      Heaplet.Holds g m' (Heaplet.op h' F) ∧
      m'.stackDepth = m.stackDepth ∧
      os'.errnoBlk = os.errnoBlk ∧
      NoSig (os.sealSig (isSigExt name) os') ∧
      (∀ b bs, m.hasRoCStr b bs → m'.hasRoCStr b bs)

/-- **Direct call of an external function** justified by `DirectExtValid`, exposing both a
non-consuming `Reads` premise `φ` and `CGS.errnoBlk`. -/
theorem wpA_call_ext_direct {dst? : Option String} {callee : Expr} {args : List Expr}
    {sym : SymRef} {rty : CTy} {ptys : List CTy} {va : Bool} {argVals : List AbsVal}
    (φ : Mem → OSState → Prop) (P : BlockId → Heaplet → Prop) (Post : BlockId → AbsVal → Heaplet → Prop)
    (hnfn : prog.findFn? sym = none)
    (hext : DirectExtValid ext sym.name argVals φ P Post)
    (hlen : if va then ptys.length ≤ argVals.length else argVals.length = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hdst : ∀ rv h', Post (CGS.errnoBlk (GF := GF)) rv h' →
      ∃ env', bindRet tysL env dst? rv = some env') :
    iprop(((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
          evalListA prog env args argVals) ∧
        Reads (prog := prog) (fun σ => φ σ.m σ.os)) ∧
      (lift (P (CGS.errnoBlk (GF := GF))) ∗
        ▷ (∀ rv env', ⌜bindRet tysL env dst? rv = some env'⌝ -∗
          lift (Post (CGS.errnoBlk (GF := GF)) rv) -∗
          wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  unfold wpA wpC evalA evalListA
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  iapply wp_step_frag
    (fun σ =>
      ((∀ loc addr, EnvAgree env loc → AddrEnvAgree env addr →
        ∃ sv, Eval.evalExpr prog loc addr σ.g σ.m callee = some sv ∧
          toAbsVal sv = some (.fnPtr sym (.fnPtr rty ptys va))) ∧
       (∀ loc addr, EnvAgree env loc → AddrEnvAgree env addr →
        ∃ svs, Eval.evalExprList prog loc addr σ.g σ.m args = some svs ∧
          svs.mapM toAbsVal = some argVals)) ∧
      φ σ.m σ.os)
    (P (CGS.errnoBlk (GF := GF)))
    (fun e' h' => ∃ (av : AbsVal) (env' : AbsEnv) (loc' : LocalEnv),
      bindRet tysL env dst? av = some env' ∧ Post (CGS.errnoBlk (GF := GF)) av h' ∧
      e' = .run .skip ({ mkFrame c loc' addr tys sblks with rest := k ++ K } :: rest) ∧
      LocalsAre tysL env' blks loc' addr tys sblks)
    (by
      intro o σ h F ⟨⟨hcal, hargsE⟩, hφ⟩ hP hop
      obtain ⟨svC, hevC, htoC⟩ := hcal loc addr hl.vals hl.addrs
      obtain ⟨sargs, hevA, hmapA⟩ := hargsE loc addr hl.vals hl.addrs
      cases toAbsVal_fnPtr htoC
      have hlenSA : sargs.length = argVals.length := mapM_length hmapA
      obtain ⟨coerced, hco, hmapC⟩ := coerceArgs_gen_sound (ptys := ptys) (va := va)
        (by rw [hlenSA]; exact hlen) hmapA hcast
      obtain ⟨hnva, hbody⟩ := hext
      have hP' : P σ.os.errnoBlk h := by rwa [hop.2.2.2.2]
      obtain ⟨rv, av, h', m', os', hout, hto, hpost, hc', hh', hsd, herrnoEq, hns', hroPres⟩ :=
        hbody o σ.g σ.m σ.os coerced h F hmapC hφ hP' hop.1 hop.2.1 hop.2.2.1
      have hpost' : Post (CGS.errnoBlk (GF := GF)) av h' := by rwa [← hop.2.2.2.2]
      obtain ⟨env', hb⟩ := hdst av h' hpost'
      obtain ⟨loc', hl', hbindEq⟩ := bindRet_sound hl hto hb
      refine ⟨_, ⟨σ.g, m', σ.os.sealSig (isSigExt sym.name) os'⟩, h', ?_,
        ⟨hc', hh', hns',
          (fun bs hbs => let ⟨b', hro⟩ := hop.2.2.2.1 bs hbs; ⟨b', hroPres b' bs hro⟩),
          herrnoEq.trans hop.2.2.2.2⟩,
        Nat.le_of_eq hsd.symm, av, env', loc', hb, hpost', rfl, hl'⟩
      rw [(stepStmt_call_ext_ok hevC hevA hnfn hco hnva hout).trans
        (hbindEq c (k ++ K) rest σ.g m' _)]
      rfl)
  isplit
  · icases H with ⟨H, -⟩
    iapply reads_and
    isplit
    · icases H with ⟨H, -⟩; iapply reads_and $$ H
    · icases H with ⟨-, H⟩; iexact H
  · icases H with ⟨-, ⟨Hpre, H⟩⟩
    isplitl [Hpre]
    · iexact Hpre
    iintro !> %e' %h' %hp Hf
    obtain ⟨av, env', loc', hb, hpost, rfl, hl'⟩ := hp
    iapply H $$ %av %env' %hb [Hf] %loc' %addr %tys %sblks %hl' %rest %Φ Hk
    unfold lift
    iexists h'; iframe; ipureintro; exact hpost

/-! ## Abstract external validity predicates for POSIX / string syscalls (0 `Libc` imports) -/

/-- Read-only state predicate for `strncmp`: starting at `(b, off)` within `[lo, hi)`, either all
`n` bytes are concrete or a concrete NUL terminator appears strictly before index `n`. -/
def StrnReadable (m : Mem) (b : BlockId) (off : Int) (lo hi n : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧ hi ≤ blk.size ∧
    ((off.toNat + n ≤ hi ∧ ∀ i < n, ∃ u : UInt8, blk.bytes (off.toNat + i) = .byte u) ∨
     (∃ k < n, off.toNat + k + 1 ≤ hi ∧ blk.bytes (off.toNat + k) = .byte 0 ∧
       ∀ i < k, ∃ u : UInt8, blk.bytes (off.toNat + i) = .byte u))

/-- Read-only state predicate for NUL-terminated C strings (used by `strcspn`, etc.). -/
def CstrReadable (m : Mem) (b : BlockId) (off : Int) (lo hi : Nat) (str : List UInt8) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧
    off.toNat + str.length + 1 ≤ hi ∧ hi ≤ blk.size ∧
    (∀ i (hi' : i < str.length), str[i]'hi' ≠ 0 ∧ blk.bytes (off.toNat + i) = .byte (str[i]'hi')) ∧
    blk.bytes (off.toNat + str.length) = .byte 0

/-- `__errno_location()` validity in `ext`. -/
def ErrnoLocValid (ext : ExtFn) : Prop :=
  DirectExtValid ext "__errno_location" [] (fun _ _ => True) (fun _ h => h = Heaplet.empty)
    (fun eb av h' => av = .ptr eb 0 0 4 ∧ h' = Heaplet.empty)

/-- `fcntl(fd, F_GETFL/F_SETFL, arg)` (`cmd = 3 ∨ cmd = 4`) validity in `ext`. -/
def FcntlFlValid (ext : ExtFn) (tags : TypeEnv) : Prop :=
  ∀ (fd cmd arg oldErr : Int), (cmd = 3 ∨ cmd = 4) →
    DirectExtValid ext "fcntl" [.int .i32 fd, .int .i32 cmd, .int .i32 arg]
      (fun _ _ => True)
      (fun eb h => c99PointsTo tags eb 0 (.int .i32) (some (.int .i32 oldErr)) h)
      (fun eb av h' => ∃ r e' : Int, av = .int .i32 r ∧
        IntKind.i32.inRange r ∧ IntKind.i32.inRange e' ∧
        c99PointsTo tags eb 0 (.int .i32) (some (.int .i32 e')) h')

/-- `select(0, NULL, NULL, NULL, timeout)` validity in `ext`. -/
def SelectSleepValid (ext : ExtFn) (tags : TypeEnv) : Prop :=
  ∀ (bt : BlockId) (ot : Int) (lt ht : Nat) (oldErr : Int),
    0 ≤ ot → lt ≤ ot.toNat → ot.toNat + 16 ≤ ht →
    DirectExtValid ext "select" [.int .i32 0, .null, .null, .null, .ptr bt ot lt ht]
      (fun m _ => ∃ blk, m.blocks bt = some blk ∧ ht ≤ blk.size)
      (fun eb h => c99PointsTo tags eb 0 (.int .i32) (some (.int .i32 oldErr)) h)
      (fun eb av h' => ∃ r e' : Int, av = .int .i32 r ∧ (r = 0 ∨ r = -1) ∧
        IntKind.i32.inRange e' ∧
        c99PointsTo tags eb 0 (.int .i32) (some (.int .i32 e')) h')

/-- `strncmp(s1, s2, n)` validity in `ext`. -/
def StrncmpValid (ext : ExtFn) : Prop :=
  ∀ (b1 b2 : BlockId) (o1 o2 : Int) (l1 h1 l2 h2 n : Nat),
    n ≤ IntKind.u64.maxVal →
    DirectExtValid ext "strncmp" [.ptr b1 o1 l1 h1, .ptr b2 o2 l2 h2, .int .u64 n]
      (fun m _ => StrnReadable m b1 o1 l1 h1 n ∧ StrnReadable m b2 o2 l2 h2 n)
      (fun _ h => h = Heaplet.empty)
      (fun _ av h' => ∃ r : Int, av = .int .i32 r ∧ IntKind.i32.inRange r ∧ h' = Heaplet.empty)

/-- `strcspn(s1, s2)` validity in `ext`. -/
def StrcspnValid (ext : ExtFn) : Prop :=
  ∀ (b1 b2 : BlockId) (o1 o2 : Int) (l1 h1 l2 h2 : Nat) (s1 s2 : List UInt8),
    s1.length ≤ IntKind.u64.maxVal →
    DirectExtValid ext "strcspn" [.ptr b1 o1 l1 h1, .ptr b2 o2 l2 h2]
      (fun m _ => CstrReadable m b1 o1 l1 h1 s1 ∧ CstrReadable m b2 o2 l2 h2 s2)
      (fun _ h => h = Heaplet.empty)
      (fun _ av h' => ∃ idx : Nat, idx = (s1.findIdx? (fun c => s2.contains c)).getD s1.length ∧
        idx ≤ s1.length ∧ av = .int .u64 idx ∧ h' = Heaplet.empty)

/-- `n` concrete bytes readable at `(b, off)` within subobject `[lo, hi)` (`hi ≤ blk.size`). -/
def MemReadable (m : Mem) (b : BlockId) (off : Int) (lo hi n : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧
    off.toNat + n ≤ hi ∧ hi ≤ blk.size ∧
    ∀ i < n, ∃ u : UInt8, blk.bytes (off.toNat + i) = .byte u

/-- `memcmp(s1, s2, n)` validity in `ext`. -/
def MemcmpValid (ext : ExtFn) : Prop :=
  ∀ (b1 b2 : BlockId) (o1 o2 : Int) (l1 h1 l2 h2 n : Nat),
    n ≤ IntKind.u64.maxVal →
    DirectExtValid ext "memcmp" [.ptr b1 o1 l1 h1, .ptr b2 o2 l2 h2, .int .u64 n]
      (fun m _ => MemReadable m b1 o1 l1 h1 n ∧ MemReadable m b2 o2 l2 h2 n)
      (fun _ h => h = Heaplet.empty)
      (fun _ av h' => ∃ r : Int, av = .int .i32 r ∧ IntKind.i32.inRange r ∧ h' = Heaplet.empty)

/-- `clock_gettime(clkId, tp)` validity in `ext`.
Per POSIX.1-2008 / Linux LP64, `CLOCK_REALTIME` (`clkId = 0`) always returns `0` on a valid
writable 16-byte `timespec *`; other clocks may return `-1` (leaving `tp` unchanged and updating
`errno`) or `0` (initializing `tp` with `0 ≤ tv_sec ≤ 2^62`, `0 ≤ tv_nsec ≤ 999999999`). -/
def ClockGettimeValid (ext : ExtFn) (tags : TypeEnv) : Prop :=
  ∀ (clkId : Int) (bt : BlockId) (ot : Int) (lt ht sz : Nat)
      (oldBs : List (Option UInt8)) (oldErr : Int),
    0 ≤ ot → lt ≤ ot.toNat → ot.toNat + 16 ≤ ht → ht ≤ sz → oldBs.length = 16 →
    DirectExtValid ext "clock_gettime" [.int .i32 clkId, .ptr bt ot lt ht]
      (fun m _ => ∃ blk, m.blocks bt = some blk ∧ blk.size = sz ∧ blk.perm = .rw ∧ blk.roRanges = [])
      (fun eb h => (@Logic.Interface.IProp.sep Heaplet _
        (c99PointsTo tags eb 0 (.int .i32) (some (.int .i32 oldErr)))
        (c99ByteSlice bt ot oldBs)) h)
      (fun eb av h' => ∃ r e' : Int, av = .int .i32 r ∧ IntKind.i32.inRange e' ∧
        ((r = -1 ∧ clkId ≠ 0 ∧ (@Logic.Interface.IProp.sep Heaplet _
            (c99PointsTo tags eb 0 (.int .i32) (some (.int .i32 e')))
            (c99ByteSlice bt ot oldBs)) h') ∨
         (r = 0 ∧ ∃ (sec nsec : Int) (us1 us2 : List UInt8) (sv1 sv2 : Val),
            0 ≤ sec ∧ sec ≤ 2 ^ 62 ∧ 0 ≤ nsec ∧ nsec ≤ 999999999 ∧
            us1.length = 8 ∧ us2.length = 8 ∧
            decodeVal (.int .i64) (us1.map MemByte.byte) = some sv1 ∧
            toAbsVal sv1 = some (.int .i64 sec) ∧
            decodeVal (.int .i64) (us2.map MemByte.byte) = some sv2 ∧
            toAbsVal sv2 = some (.int .i64 nsec) ∧
            (@Logic.Interface.IProp.sep Heaplet _
              (c99PointsTo tags eb 0 (.int .i32) (some (.int .i32 e')))
              (c99ByteSlice bt ot (us1.map some ++ us2.map some))) h')))

/-! ## Iris-level WP rules for `__errno_location`, `fcntl`, `select`, `strncmp`, `strcspn` -/

/-- `dst = __errno_location()`: returns `.ptr CGS.errnoBlk 0 0 4` with zero heap footprint. -/
theorem wpA_errno_location {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    (hExt : ErrnoLocValid ext) (hname : sym.name = "__errno_location")
    (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 0 else 0 = ptys.length)
    (hdst : castLocal tysL dst (.ptr (CGS.errnoBlk (GF := GF)) 0 0 4) =
      some (.ptr (CGS.errnoBlk (GF := GF)) 0 0 4)) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args []) ∧
      ▷ wpA prog ext K c .skip k tysL
          (env.update dst (.ptr (CGS.errnoBlk (GF := GF)) 0 0 4)) blks Q)
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_bupd_ext
  imod (show ⊢ iprop(|==> ownFrag (GF := GF) Heaplet.empty) from
    iOwn_unit (F := HeapF) (γ := CGS.γ (GF := GF)) (ε := UORA.unit)) with Hemp
  imodintro
  iapply wpA_call_ext_direct (φ := fun _ _ => True) (P := fun _ h => h = Heaplet.empty)
    (Post := fun eb av h' => av = .ptr eb 0 0 4 ∧ h' = Heaplet.empty)
    hnfn (by rw [hname]; exact hExt) hlen (fun _ _ hm => by simp at hm)
    (fun rv _ ⟨hrv, _⟩ => ⟨env.update dst (.ptr (CGS.errnoBlk (GF := GF)) 0 0 4), by
      subst hrv; simp [bindRet, hdst]⟩)
  isplit
  · isplit
    · icases H with ⟨H, -⟩; iexact H
    · iapply reads_pure (fun _ => trivial)
  · isplitl [Hemp]
    · unfold lift; iexists Heaplet.empty; iframe; ipureintro; rfl
    · icases H with ⟨-, Hk⟩
      iintro !> %rv %env' %hbr Hpost
      unfold lift
      icases Hpost with ⟨%_, ⟨%hrv, -⟩, -⟩
      subst hrv
      simp only [bindRet, hdst, Option.map_some, Option.some.injEq] at hbr; subst hbr
      iexact Hk
where
  wpA_bupd_ext {s : Stmt} :
      iprop(|==> wpA prog ext K c s k tysL env blks Q) ⊢ wpA prog ext K c s k tysL env blks Q := by
    unfold wpA wpC
    iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
    iapply fupd_wp; imod H; imodintro
    iapply H $$ %loc %addr %tys %sblks %hl %rest %Φ Hk

/-- `dst = fcntl(fd, cmd, arg)` for `cmd = 3` (`F_GETFL`) or `cmd = 4` (`F_SETFL`). -/
theorem wpA_fcntl_fl {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {fd cmd arg : Int}
    (hExt : FcntlFlValid ext prog.tags) (hname : sym.name = "fcntl")
    (hnfn : prog.findFn? sym = none) (hcmd : cmd = 3 ∨ cmd = 4)
    (hlen : if va then ptys.length ≤ 3 else 3 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.int .i32 fd, .int .i32 cmd, .int .i32 arg].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hdst : ∀ r : Int, IntKind.i32.inRange r → castLocal tysL dst (.int .i32 r) = some (.int .i32 r)) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.int .i32 fd, .int .i32 cmd, .int .i32 arg]) ∧
      (errnoAny prog.tags ∗
        ▷ (∀ r : Int, ⌜IntKind.i32.inRange r⌝ -∗ errnoAny prog.tags -∗
          wpA prog ext K c .skip k tysL (env.update dst (.int .i32 r)) blks Q)))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  iintro H
  unfold errnoAny errnoPt
  ihave Hsep : iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args [.int .i32 fd, .int .i32 cmd, .int .i32 arg]) ∧
      (∃ oldErr : Int, lift (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 oldErr))) ∗
        ▷ (∀ r : Int, ⌜IntKind.i32.inRange r⌝ -∗
          (∃ v : Int, lift (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 v)))) -∗
          wpA prog ext K c .skip k tysL (env.update dst (.int .i32 r)) blks Q))) $$ [H]
  · isplit
    · icases H with ⟨H, -⟩; iexact H
    · icases H with ⟨-, ⟨⟨%oldErr, Herr⟩, Hk⟩⟩
      iexists oldErr; iframe
  icases and_exists_left.mp $$ Hsep with ⟨%oldErr, H⟩
  iapply wpA_call_ext_direct (rty := rty) (φ := fun _ _ => True)
    (P := fun eb h => c99PointsTo prog.tags eb 0 (.int .i32) (some (.int .i32 oldErr)) h)
    (Post := fun eb av h' => ∃ r e' : Int, av = .int .i32 r ∧
      IntKind.i32.inRange r ∧ IntKind.i32.inRange e' ∧
      c99PointsTo prog.tags eb 0 (.int .i32) (some (.int .i32 e')) h')
    hnfn (by rw [hname]; exact hExt fd cmd arg oldErr hcmd) hlen hcast
    (fun rv _ ⟨r, _, hrv, hr, _, _⟩ => ⟨env.update dst (.int .i32 r), by
      subst hrv; simp [bindRet, hdst r hr]⟩)
  isplit
  · isplit
    · icases H with ⟨H, -⟩; iexact H
    · iapply reads_pure (fun _ => trivial)
  · icases H with ⟨-, ⟨Herr, Hk⟩⟩
    isplitl [Herr]
    · iexact Herr
    · iintro !> %rv %env' %hbr Hpost
      unfold lift
      icases Hpost with ⟨%h', ⟨%r, %e', %hrv, %hr, _, %hpt⟩, Hf⟩
      subst hrv
      simp only [bindRet, hdst r hr, Option.map_some, Option.some.injEq] at hbr; subst hbr
      iapply Hk $$ %r %hr [Hf]
      iexists e', h'; iframe; ipureintro; exact hpt

/-- `dst = select(0, NULL, NULL, NULL, timeout)` (sleep form). -/
theorem wpA_select_sleep {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {bt : BlockId} {ot : Int} {lt ht : Nat}
    (hExt : SelectSleepValid ext prog.tags) (hname : sym.name = "select")
    (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 5 else 5 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.int .i32 0, .null, .null, .null, .ptr bt ot lt ht].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hot : 0 ≤ ot) (hlt : lt ≤ ot.toNat) (hht : ot.toNat + 16 ≤ ht)
    (hdst0 : castLocal tysL dst (.int .i32 0) = some (.int .i32 0))
    (hdstM1 : castLocal tysL dst (.int .i32 (-1)) = some (.int .i32 (-1))) :
    iprop(((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
          evalListA prog env args [.int .i32 0, .null, .null, .null, .ptr bt ot lt ht]) ∧
        Reads (LiveAt (prog := prog) bt ht)) ∧
      (errnoAny prog.tags ∗
        ▷ (∀ r : Int, ⌜r = 0 ∨ r = -1⌝ -∗ errnoAny prog.tags -∗
          wpA prog ext K c .skip k tysL (env.update dst (.int .i32 r)) blks Q)))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  iintro H
  unfold errnoAny errnoPt LiveAt
  ihave Hsep : iprop(((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
          evalListA prog env args [.int .i32 0, .null, .null, .null, .ptr bt ot lt ht]) ∧
        Reads (prog := prog) (fun σ => ∃ blk, σ.m.blocks bt = some blk ∧ ht ≤ blk.size)) ∧
      (∃ oldErr : Int, lift (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 oldErr))) ∗
        ▷ (∀ r : Int, ⌜r = 0 ∨ r = -1⌝ -∗
          (∃ v : Int, lift (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 v)))) -∗
          wpA prog ext K c .skip k tysL (env.update dst (.int .i32 r)) blks Q))) $$ [H]
  · isplit
    · icases H with ⟨H, -⟩; iexact H
    · icases H with ⟨-, ⟨⟨%oldErr, Herr⟩, Hk⟩⟩
      iexists oldErr; iframe
  icases and_exists_left.mp $$ Hsep with ⟨%oldErr, H⟩
  iapply wpA_call_ext_direct (rty := rty) (φ := fun m _ => ∃ blk, m.blocks bt = some blk ∧ ht ≤ blk.size)
    (P := fun eb h => c99PointsTo prog.tags eb 0 (.int .i32) (some (.int .i32 oldErr)) h)
    (Post := fun eb av h' => ∃ r e' : Int, av = .int .i32 r ∧ (r = 0 ∨ r = -1) ∧
      IntKind.i32.inRange e' ∧
      c99PointsTo prog.tags eb 0 (.int .i32) (some (.int .i32 e')) h')
    hnfn (by rw [hname]; exact hExt bt ot lt ht oldErr hot hlt hht) hlen hcast
    (fun rv _ ⟨r, _, hrv, hr, _, _⟩ => by
      subst hrv
      rcases hr with rfl | rfl
      · exact ⟨env.update dst (.int .i32 0), by simp [bindRet, hdst0]⟩
      · exact ⟨env.update dst (.int .i32 (-1)), by simp [bindRet, hdstM1]⟩)
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨Herr, Hk⟩⟩
    isplitl [Herr]
    · iexact Herr
    · iintro !> %rv %env' %hbr Hpost
      unfold lift
      icases Hpost with ⟨%h', ⟨%r, %e', %hrv, %hr, _, %hpt⟩, Hf⟩
      subst hrv
      have hcastR : castLocal tysL dst (.int .i32 r) = some (.int .i32 r) := by
        rcases hr with rfl | rfl; exact hdst0; exact hdstM1
      simp only [bindRet, hcastR, Option.map_some, Option.some.injEq] at hbr; subst hbr
      iapply Hk $$ %r %hr [Hf]
      iexists e', h'; iframe; ipureintro; exact hpt

/-- `dst = strncmp(s1, s2, n)` with zero heap consumption (`Reads (StrnReadable ...)`). -/
theorem wpA_strncmp {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {b1 b2 : BlockId} {o1 o2 : Int} {l1 h1 l2 h2 n : Nat}
    (hExt : StrncmpValid ext) (hname : sym.name = "strncmp")
    (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 3 else 3 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr b1 o1 l1 h1, .ptr b2 o2 l2 h2, .int .u64 n].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hnMax : n ≤ IntKind.u64.maxVal)
    (hdst : ∀ r : Int, IntKind.i32.inRange r → castLocal tysL dst (.int .i32 r) = some (.int .i32 r)) :
    iprop(((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
          evalListA prog env args [.ptr b1 o1 l1 h1, .ptr b2 o2 l2 h2, .int .u64 n]) ∧
        Reads (prog := prog) (fun σ => StrnReadable σ.m b1 o1 l1 h1 n ∧ StrnReadable σ.m b2 o2 l2 h2 n)) ∧
      ▷ (∀ r : Int, ⌜IntKind.i32.inRange r⌝ -∗
        wpA prog ext K c .skip k tysL (env.update dst (.int .i32 r)) blks Q))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_bupd_ext
  imod (show ⊢ iprop(|==> ownFrag (GF := GF) Heaplet.empty) from
    iOwn_unit (F := HeapF) (γ := CGS.γ (GF := GF)) (ε := UORA.unit)) with Hemp
  imodintro
  iapply wpA_call_ext_direct
    (φ := fun m _ => StrnReadable m b1 o1 l1 h1 n ∧ StrnReadable m b2 o2 l2 h2 n)
    (P := fun _ h => h = Heaplet.empty)
    (Post := fun _ av h' => ∃ r : Int, av = .int .i32 r ∧ IntKind.i32.inRange r ∧ h' = Heaplet.empty)
    hnfn (by rw [hname]; exact hExt b1 b2 o1 o2 l1 h1 l2 h2 n hnMax) hlen hcast
    (fun rv _ ⟨r, hrv, hr, _⟩ => ⟨env.update dst (.int .i32 r), by
      subst hrv; simp [bindRet, hdst r hr]⟩)
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · isplitl [Hemp]
    · unfold lift; iexists Heaplet.empty; iframe; ipureintro; rfl
    · icases H with ⟨-, Hk⟩
      iintro !> %rv %env' %hbr Hpost
      unfold lift
      icases Hpost with ⟨%_, ⟨%r, %hrv, %hr, -⟩, -⟩
      subst hrv
      simp only [bindRet, hdst r hr, Option.map_some, Option.some.injEq] at hbr; subst hbr
      iapply Hk $$ %r %hr
where
  wpA_bupd_ext {s : Stmt} :
      iprop(|==> wpA prog ext K c s k tysL env blks Q) ⊢ wpA prog ext K c s k tysL env blks Q := by
    unfold wpA wpC
    iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
    iapply fupd_wp; imod H; imodintro
    iapply H $$ %loc %addr %tys %sblks %hl %rest %Φ Hk

/-- `dst = strcspn(s1, s2)` with zero heap consumption (`Reads (CstrReadable ...)`). -/
theorem wpA_strcspn {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {b1 b2 : BlockId} {o1 o2 : Int} {l1 h1 l2 h2 : Nat} {s1 s2 : List UInt8}
    (hExt : StrcspnValid ext) (hname : sym.name = "strcspn")
    (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 2 else 2 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr b1 o1 l1 h1, .ptr b2 o2 l2 h2].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hs1Max : s1.length ≤ IntKind.u64.maxVal)
    (hdst : ∀ idx : Nat, idx ≤ s1.length → castLocal tysL dst (.int .u64 idx) = some (.int .u64 idx)) :
    iprop(((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
          evalListA prog env args [.ptr b1 o1 l1 h1, .ptr b2 o2 l2 h2]) ∧
        Reads (prog := prog) (fun σ => CstrReadable σ.m b1 o1 l1 h1 s1 ∧ CstrReadable σ.m b2 o2 l2 h2 s2)) ∧
      ▷ (∀ idx : Nat, ⌜idx = (s1.findIdx? (fun c => s2.contains c)).getD s1.length ∧ idx ≤ s1.length⌝ -∗
        wpA prog ext K c .skip k tysL (env.update dst (.int .u64 idx)) blks Q))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_bupd_ext
  imod (show ⊢ iprop(|==> ownFrag (GF := GF) Heaplet.empty) from
    iOwn_unit (F := HeapF) (γ := CGS.γ (GF := GF)) (ε := UORA.unit)) with Hemp
  imodintro
  iapply wpA_call_ext_direct
    (φ := fun m _ => CstrReadable m b1 o1 l1 h1 s1 ∧ CstrReadable m b2 o2 l2 h2 s2)
    (P := fun _ h => h = Heaplet.empty)
    (Post := fun _ av h' => ∃ idx : Nat, idx = (s1.findIdx? (fun c => s2.contains c)).getD s1.length ∧
      idx ≤ s1.length ∧ av = .int .u64 idx ∧ h' = Heaplet.empty)
    hnfn (by rw [hname]; exact hExt b1 b2 o1 o2 l1 h1 l2 h2 s1 s2 hs1Max) hlen hcast
    (fun rv _ ⟨idx, _, hle, hrv, _⟩ => ⟨env.update dst (.int .u64 idx), by
      subst hrv; simp [bindRet, hdst idx hle]⟩)
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · isplitl [Hemp]
    · unfold lift; iexists Heaplet.empty; iframe; ipureintro; rfl
    · icases H with ⟨-, Hk⟩
      iintro !> %rv %env' %hbr Hpost
      unfold lift
      icases Hpost with ⟨%_, ⟨%idx, %heq, %hle, %hrv, -⟩, -⟩
      subst hrv
      simp only [bindRet, hdst idx hle, Option.map_some, Option.some.injEq] at hbr; subst hbr
      iapply Hk $$ %idx %⟨heq, hle⟩
where
  wpA_bupd_ext {s : Stmt} :
      iprop(|==> wpA prog ext K c s k tysL env blks Q) ⊢ wpA prog ext K c s k tysL env blks Q := by
    unfold wpA wpC
    iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
    iapply fupd_wp; imod H; imodintro
    iapply H $$ %loc %addr %tys %sblks %hl %rest %Φ Hk

/-- Derive `Reads (MemReadable …)` non-consumingly from `Reads (LiveAt b hi)` and a concrete
`c99ByteSlice b baseOff bs`. -/
theorem reads_memReadable_of_byteSlice {b : BlockId} {baseOff off : Int} {lo hi n : Nat}
    {bs : List (Option UInt8)}
    (hoff : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat + n ≤ hi)
    (hge : baseOff.toNat ≤ off.toNat)
    (hle : off.toNat + n ≤ baseOff.toNat + bs.length)
    (hconcr : ∀ i < n, ∃ u : UInt8, bs[off.toNat - baseOff.toNat + i]? = some (some u)) :
    iprop(Reads (LiveAt (prog := prog) b hi) ∧ lift (c99ByteSlice b baseOff bs))
    ⊢ Reads (prog := prog) (fun σ => MemReadable σ.m b off lo hi n) := by
  iintro H
  iapply reads_mono (φ := fun σ => LiveAt (prog := prog) b hi σ ∧
      ∃ raw, bytesMatch bs raw ∧
        ∃ F, Heaplet.Holds σ.g σ.m (Heaplet.op (Heaplet.ofBytesOnly b baseOff.toNat raw) F))
  · intro σ ⟨⟨blk, hblk, hsz⟩, raw, hm, F, hholds⟩
    refine ⟨blk, hblk, hoff, hlo, hhi, hsz, fun i hiLt => ?_⟩
    obtain ⟨u, hu⟩ := hconcr i hiLt
    have hidx : off.toNat - baseOff.toNat + i < bs.length := by omega
    rw [List.getElem?_eq_getElem hidx] at hu
    have hbi : bs[off.toNat - baseOff.toNat + i]'hidx = some u := Option.some.inj hu
    have hmi := hm.2 (off.toNat - baseOff.toNat + i) hidx
    rw [hbi] at hmi
    have hlenEq : raw.length = bs.length := hm.1
    have hidxRaw : off.toNat - baseOff.toNat + i < raw.length := by omega
    rw [List.getElem?_eq_getElem hidxRaw] at hmi
    have hrawI : raw[off.toNat - baseOff.toNat + i]'hidxRaw = .byte u := Option.some.inj hmi
    have hbyte : (Heaplet.op (Heaplet.ofBytesOnly b baseOff.toNat raw) F).bytes (b, off.toNat + i) = some (.byte u) := by
      have hsub : off.toNat + i - baseOff.toNat = off.toNat - baseOff.toNat + i := by omega
      simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofBytesOnly, beq_self_eq_true,
        show baseOff.toNat ≤ off.toNat + i by omega,
        show off.toNat + i < baseOff.toNat + raw.length by omega, _root_.and_self, ↓reduceIte, hsub,
        List.getElem?_eq_getElem hidxRaw, hrawI]
    obtain ⟨blk', hblk', _, hby⟩ := hholds.2.1 b (off.toNat + i) (.byte u) hbyte
    rw [hblk] at hblk'; cases hblk'
    exact ⟨u, hby⟩
  · iapply reads_and
    isplit
    · icases H with ⟨Hl, -⟩; iexact Hl
    · icases H with ⟨-, Hsl⟩
      iapply reads_lift (fun _ _ F ⟨_, raw, hm, hrfl⟩ hop => by
        subst hrfl; exact ⟨raw, hm, F, hop.2.1⟩) $$ Hsl

/-- `dst = memcmp(s1, s2, n)` with zero heap consumption (`Reads (MemReadable …)`). -/
theorem wpA_memcmp {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {b1 b2 : BlockId} {o1 o2 : Int} {l1 h1 l2 h2 n : Nat}
    (hExt : MemcmpValid ext) (hname : sym.name = "memcmp")
    (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 3 else 3 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.ptr b1 o1 l1 h1, .ptr b2 o2 l2 h2, .int .u64 n].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hnMax : n ≤ IntKind.u64.maxVal)
    (hdst : ∀ r : Int, IntKind.i32.inRange r → castLocal tysL dst (.int .i32 r) = some (.int .i32 r)) :
    iprop(((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
          evalListA prog env args [.ptr b1 o1 l1 h1, .ptr b2 o2 l2 h2, .int .u64 n]) ∧
        Reads (prog := prog) (fun σ => MemReadable σ.m b1 o1 l1 h1 n ∧ MemReadable σ.m b2 o2 l2 h2 n)) ∧
      ▷ (∀ r : Int, ⌜IntKind.i32.inRange r⌝ -∗
        wpA prog ext K c .skip k tysL (env.update dst (.int .i32 r)) blks Q))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_bupd_ext
  imod (show ⊢ iprop(|==> ownFrag (GF := GF) Heaplet.empty) from
    iOwn_unit (F := HeapF) (γ := CGS.γ (GF := GF)) (ε := UORA.unit)) with Hemp
  imodintro
  iapply wpA_call_ext_direct
    (φ := fun m _ => MemReadable m b1 o1 l1 h1 n ∧ MemReadable m b2 o2 l2 h2 n)
    (P := fun _ h => h = Heaplet.empty)
    (Post := fun _ av h' => ∃ r : Int, av = .int .i32 r ∧ IntKind.i32.inRange r ∧ h' = Heaplet.empty)
    hnfn (by rw [hname]; exact hExt b1 b2 o1 o2 l1 h1 l2 h2 n hnMax) hlen hcast
    (fun rv _ ⟨r, hrv, hr, _⟩ => ⟨env.update dst (.int .i32 r), by
      subst hrv; simp [bindRet, hdst r hr]⟩)
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · isplitl [Hemp]
    · unfold lift; iexists Heaplet.empty; iframe; ipureintro; rfl
    · icases H with ⟨-, Hk⟩
      iintro !> %rv %env' %hbr Hpost
      unfold lift
      icases Hpost with ⟨%_, ⟨%r, %hrv, %hr, -⟩, -⟩
      subst hrv
      simp only [bindRet, hdst r hr, Option.map_some, Option.some.injEq] at hbr; subst hbr
      iapply Hk $$ %r %hr
where
  wpA_bupd_ext {s : Stmt} :
      iprop(|==> wpA prog ext K c s k tysL env blks Q) ⊢ wpA prog ext K c s k tysL env blks Q := by
    unfold wpA wpC
    iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
    iapply fupd_wp; imod H; imodintro
    iapply H $$ %loc %addr %tys %sblks %hl %rest %Φ Hk

/-- `dst = clock_gettime(clkId, tp)` updating `errnoAny` and the 16-byte `timespec` slice.
When `clkId = 0` (`CLOCK_REALTIME`), the failure branch has `0 ≠ 0` so it closes trivially. -/
theorem wpA_clock_gettime {dst : String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool}
    {clkId : Int} {bt : BlockId} {ot : Int} {lt ht sz : Nat} {oldBs : List (Option UInt8)}
    (hExt : ClockGettimeValid ext prog.tags) (hname : sym.name = "clock_gettime")
    (hnfn : prog.findFn? sym = none)
    (hlen : if va then ptys.length ≤ 2 else 2 = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip ([AbsVal.int .i32 clkId, .ptr bt ot lt ht].take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hot : 0 ≤ ot) (hlt : lt ≤ ot.toNat) (hht : ot.toNat + 16 ≤ ht)
    (hsz : ht ≤ sz) (holdLen : oldBs.length = 16)
    (hdst0 : castLocal tysL dst (.int .i32 0) = some (.int .i32 0))
    (hdstM1 : castLocal tysL dst (.int .i32 (-1)) = some (.int .i32 (-1))) :
    iprop(((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
          evalListA prog env args [.int .i32 clkId, .ptr bt ot lt ht]) ∧
        Reads (prog := prog) (fun σ => ∃ blk, σ.m.blocks bt = some blk ∧ blk.size = sz ∧
          blk.perm = .rw ∧ blk.roRanges = [])) ∧
      (errnoAny prog.tags ∗ lift (c99ByteSlice bt ot oldBs) ∗
        ▷ ((⌜clkId ≠ 0⌝ -∗ errnoAny prog.tags -∗ lift (c99ByteSlice bt ot oldBs) -∗
            wpA prog ext K c .skip k tysL (env.update dst (.int .i32 (-1))) blks Q) ∧
          (∀ (sec nsec : Int) (us1 us2 : List UInt8) (sv1 sv2 : Val),
            ⌜0 ≤ sec ∧ sec ≤ 2 ^ 62 ∧ 0 ≤ nsec ∧ nsec ≤ 999999999 ∧
              us1.length = 8 ∧ us2.length = 8 ∧
              decodeVal (.int .i64) (us1.map MemByte.byte) = some sv1 ∧
              toAbsVal sv1 = some (.int .i64 sec) ∧
              decodeVal (.int .i64) (us2.map MemByte.byte) = some sv2 ∧
              toAbsVal sv2 = some (.int .i64 nsec)⌝ -∗
            errnoAny prog.tags -∗
            lift (c99ByteSlice bt ot (us1.map some ++ us2.map some)) -∗
            wpA prog ext K c .skip k tysL (env.update dst (.int .i32 0)) blks Q))))
    ⊢ wpA prog ext K c (.call (some dst) callee args) k tysL env blks Q := by
  iintro H
  unfold errnoAny errnoPt
  ihave Hsep : iprop(((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
          evalListA prog env args [.int .i32 clkId, .ptr bt ot lt ht]) ∧
        Reads (prog := prog) (fun σ => ∃ blk, σ.m.blocks bt = some blk ∧ blk.size = sz ∧
          blk.perm = .rw ∧ blk.roRanges = [])) ∧
      (∃ oldErr : Int,
        lift (@Logic.Interface.IProp.sep Heaplet _
          (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 oldErr)))
          (c99ByteSlice bt ot oldBs)) ∗
        ▷ ((⌜clkId ≠ 0⌝ -∗
            (∃ v : Int, lift (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 v)))) -∗
            lift (c99ByteSlice bt ot oldBs) -∗
            wpA prog ext K c .skip k tysL (env.update dst (.int .i32 (-1))) blks Q) ∧
          (∀ (sec nsec : Int) (us1 us2 : List UInt8) (sv1 sv2 : Val),
            ⌜0 ≤ sec ∧ sec ≤ 2 ^ 62 ∧ 0 ≤ nsec ∧ nsec ≤ 999999999 ∧
              us1.length = 8 ∧ us2.length = 8 ∧
              decodeVal (.int .i64) (us1.map MemByte.byte) = some sv1 ∧
              toAbsVal sv1 = some (.int .i64 sec) ∧
              decodeVal (.int .i64) (us2.map MemByte.byte) = some sv2 ∧
              toAbsVal sv2 = some (.int .i64 nsec)⌝ -∗
            (∃ v : Int, lift (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 v)))) -∗
            lift (c99ByteSlice bt ot (us1.map some ++ us2.map some)) -∗
            wpA prog ext K c .skip k tysL (env.update dst (.int .i32 0)) blks Q)))) $$ [H]
  · isplit
    · icases H with ⟨H, -⟩; iexact H
    · icases H with ⟨-, ⟨⟨%oldErr, Herr⟩, Hbs, Hk⟩⟩
      iexists oldErr
      isplitl [Herr Hbs]
      · iapply (lift_sep _ _).mpr; iframe
      · iexact Hk
  icases and_exists_left.mp $$ Hsep with ⟨%oldErr, H⟩
  iapply wpA_call_ext_direct (rty := rty)
    (φ := fun m _ => ∃ blk, m.blocks bt = some blk ∧ blk.size = sz ∧ blk.perm = .rw ∧ blk.roRanges = [])
    (P := fun eb h => (@Logic.Interface.IProp.sep Heaplet _
      (c99PointsTo prog.tags eb 0 (.int .i32) (some (.int .i32 oldErr)))
      (c99ByteSlice bt ot oldBs)) h)
    (Post := fun eb av h' => ∃ r e' : Int, av = .int .i32 r ∧ IntKind.i32.inRange e' ∧
      ((r = -1 ∧ clkId ≠ 0 ∧ (@Logic.Interface.IProp.sep Heaplet _
          (c99PointsTo prog.tags eb 0 (.int .i32) (some (.int .i32 e')))
          (c99ByteSlice bt ot oldBs)) h') ∨
       (r = 0 ∧ ∃ (sec nsec : Int) (us1 us2 : List UInt8) (sv1 sv2 : Val),
          0 ≤ sec ∧ sec ≤ 2 ^ 62 ∧ 0 ≤ nsec ∧ nsec ≤ 999999999 ∧
          us1.length = 8 ∧ us2.length = 8 ∧
          decodeVal (.int .i64) (us1.map MemByte.byte) = some sv1 ∧
          toAbsVal sv1 = some (.int .i64 sec) ∧
          decodeVal (.int .i64) (us2.map MemByte.byte) = some sv2 ∧
          toAbsVal sv2 = some (.int .i64 nsec) ∧
          (@Logic.Interface.IProp.sep Heaplet _
            (c99PointsTo prog.tags eb 0 (.int .i32) (some (.int .i32 e')))
            (c99ByteSlice bt ot (us1.map some ++ us2.map some))) h')))
    hnfn (by rw [hname]; exact hExt clkId bt ot lt ht sz oldBs oldErr hot hlt hht hsz holdLen)
    hlen hcast
    (fun rv _ ⟨r, _, hrv, _, hdisj⟩ => by
      subst hrv
      rcases hdisj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨env.update dst (.int .i32 (-1)), by simp [bindRet, hdstM1]⟩
      · exact ⟨env.update dst (.int .i32 0), by simp [bindRet, hdst0]⟩)
  isplit
  · icases H with ⟨H, -⟩; iexact H
  · icases H with ⟨-, ⟨Hpre, Hk⟩⟩
    isplitl [Hpre]; · iexact Hpre
    iintro !> %rv %env' %hbr Hpost
    ihave Hpost' : iprop(∃ h' : Heaplet,
        ⌜∃ r e' : Int, rv = .int .i32 r ∧ IntKind.i32.inRange e' ∧
          ((r = -1 ∧ clkId ≠ 0 ∧ (@Logic.Interface.IProp.sep Heaplet _
              (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 e')))
              (c99ByteSlice bt ot oldBs)) h') ∨
           (r = 0 ∧ ∃ (sec nsec : Int) (us1 us2 : List UInt8) (sv1 sv2 : Val),
              0 ≤ sec ∧ sec ≤ 2 ^ 62 ∧ 0 ≤ nsec ∧ nsec ≤ 999999999 ∧
              us1.length = 8 ∧ us2.length = 8 ∧
              decodeVal (.int .i64) (us1.map MemByte.byte) = some sv1 ∧
              toAbsVal sv1 = some (.int .i64 sec) ∧
              decodeVal (.int .i64) (us2.map MemByte.byte) = some sv2 ∧
              toAbsVal sv2 = some (.int .i64 nsec) ∧
              (@Logic.Interface.IProp.sep Heaplet _
                (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 e')))
                (c99ByteSlice bt ot (us1.map some ++ us2.map some))) h'))⌝ ∗
        ownFrag h') $$ [Hpost]
    · unfold lift; iexact Hpost
    icases Hpost' with ⟨%h', ⟨%r, %e', %hrv, _, %hdisj⟩, Hf⟩
    subst hrv
    rcases hdisj with ⟨rfl, hne, hsep⟩ | ⟨rfl, sec, nsec, us1, us2, sv1, sv2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩
    · simp only [bindRet, hdstM1, Option.map_some, Option.some.injEq] at hbr; subst hbr
      ihave Hpair : lift (@Logic.Interface.IProp.sep Heaplet _
          (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 e')))
          (c99ByteSlice bt ot oldBs)) $$ [Hf]
      · unfold lift; iexists h'; iframe; ipureintro; exact hsep
      icases (lift_sep _ _).mp $$ Hpair with ⟨Herr', Hbs'⟩
      icases Hk with ⟨Hfail, -⟩
      iapply Hfail $$ %hne [Herr'] Hbs'
      iexists e'; iexact Herr'
    · simp only [bindRet, hdst0, Option.map_some, Option.some.injEq] at hbr; subst hbr
      ihave Hpair : lift (@Logic.Interface.IProp.sep Heaplet _
          (c99PointsTo prog.tags (CGS.errnoBlk (GF := GF)) 0 (.int .i32) (some (.int .i32 e')))
          (c99ByteSlice bt ot (us1.map some ++ us2.map some))) $$ [Hf]
      · unfold lift; iexists h'; iframe; ipureintro; exact hsep
      icases (lift_sep _ _).mp $$ Hpair with ⟨Herr', Hbs'⟩
      icases Hk with ⟨-, Hok⟩
      iapply Hok $$ %sec %nsec %us1 %us2 %sv1 %sv2
        %⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ [Herr'] Hbs'
      iexists e'; iexact Herr'

end

end Logic
