import Semantics
import Spec.ContractSafety
import Logic.Interface
import Logic.Soundness.HeapPCM
import Logic.Soundness.ExprSound
import Logic.Soundness.MemSound
import Logic.Soundness.StepRel

/-!
# Complete Soundness Bridge & Adequacy (`Logic.Soundness.Adequacy`)

THE ONLY bridge layer connecting private `Semantics/` to the opaque `Logic.Interface`.
Instantiates `CProgramLogic` over the concrete `Heaplet` PCM (byte slices, allocator
domains, linear `StackFuel`) and proves EVERY structural WP rule (`wp_skip`, `wp_seq`,
`wp_conseq`, `wp_frame`, `wp_setLocal`, `wp_if`, step-index-free `wp_while`,
`wp_return_expr`, `StackFuel`-checked `wp_call_internal`, `fnValid_of_wp`,
`contract_of_wp`) plus `adequacy` into `Spec.ContractSafety`.

Upper proofs NEVER import this module and NEVER see `SafeRetN`, `Heaplet`, `StmtRel`, or `Mem`.
-/

namespace Logic.Soundness

open Core Semantics Spec Logic.Interface

/-! ## 1. Internal StmtRel-Indexed Safety & Return Postcondition (Hidden Behind Barrier) -/

private def SafeRetN (prog : Program) (ext : ExtHandler)
    (Phi : Val → Mem → OSState → Prop) : Nat → RunState → Prop
  | 0, s =>
    (s.quiet ∧ ¬ s.isUB) ∧
    (∀ rv m os, s = .returned rv m os → Phi rv m os) ∧
    (s.isReturned = true ∨ ∃ s', StmtRel prog ext s s')
  | n + 1, s =>
    (s.quiet ∧ ¬ s.isUB) ∧
    (∀ rv m os, s = .returned rv m os → Phi rv m os) ∧
    (s.isReturned = true ∨ ∃ s', StmtRel prog ext s s') ∧
    ∀ s', StmtRel prog ext s s' → SafeRetN prog ext Phi n s'

private theorem safeRetN_mono {prog : Program} {ext : ExtHandler}
    {Phi : Val → Mem → OSState → Prop} {k n : Nat} {s : RunState}
    (hle : k ≤ n) (hs : SafeRetN prog ext Phi n s) : SafeRetN prog ext Phi k s := by
  induction k generalizing n s with
  | zero =>
    cases n with
    | zero => exact hs
    | succ _ => exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨hs.1, hs.2.1, hs.2.2.1, fun s' hstep => ih (Nat.le_of_succ_le_succ hle) (hs.2.2.2 s' hstep)⟩

private theorem safeRetN_step {prog : Program} {ext : ExtHandler}
    {Phi : Val → Mem → OSState → Prop} {n : Nat} {s : RunState}
    (hprog : ∃ s', StmtRel prog ext s s')
    (hnub : ¬ s.isUB) (hnret : ∀ rv m os, s ≠ .returned rv m os)
    (hnext : ∀ k, k < n → ∀ s', StmtRel prog ext s s' → SafeRetN prog ext Phi k s')
    (hq : s.quiet := by exact And.right (by assumption)) :
    SafeRetN prog ext Phi n s := by
  cases n with
  | zero => exact ⟨⟨hq, hnub⟩, fun rv m os heq => False.elim (hnret rv m os heq), .inr hprog⟩
  | succ k =>
    exact ⟨⟨hq, hnub⟩, fun rv m os heq => False.elim (hnret rv m os heq), .inr hprog,
      fun s' hstep => hnext k (Nat.lt_succ_self k) s' hstep⟩

private theorem safeRetN_exited {prog : Program} {ext : ExtHandler}
    {Phi : Val → Mem → OSState → Prop} (c : Int) (m : Mem) (os : OSState) :
    ∀ n, SafeRetN prog ext Phi n (.exited c m os) := by
  intro n
  induction n with
  | zero => exact ⟨⟨trivial, Bool.false_ne_true⟩, (fun _ _ _ h => by cases h), Or.inr ⟨_, StmtRel.exited_self⟩⟩
  | succ n ih =>
    refine ⟨⟨trivial, Bool.false_ne_true⟩, (fun _ _ _ h => by cases h), Or.inr ⟨_, StmtRel.exited_self⟩, ?_⟩
    intro s' hstep
    cases hstep
    exact ih

private theorem safeRetN_returned {prog : Program} {ext : ExtHandler}
    {Phi : Val → Mem → OSState → Prop} {n : Nat} {rv : Val} {m : Mem} {os : OSState}
    (hphi : Phi rv m os) : SafeRetN prog ext Phi n (.returned rv m os) := by
  cases n with
  | zero =>
    refine ⟨⟨trivial, Bool.false_ne_true⟩, fun _ _ _ heq => ?_, .inl rfl⟩
    cases heq; exact hphi
  | succ k =>
    refine ⟨⟨trivial, Bool.false_ne_true⟩, fun _ _ _ heq => ?_, .inl rfl, fun s' hstep => by cases hstep⟩
    cases heq; exact hphi

private theorem star_len {α : Type} {R : α → α → Prop} {x y : α} (h : Star R x y) :
    ∃ n, ∀ (P : Nat → α → Prop),
      (∀ k a b, R a b → P (k + 1) a → P k b) →
      P n x → P 0 y := by
  induction h with
  | refl => exact ⟨0, fun _ _ hx => hx⟩
  | tail _ hyz ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun P hstep hx => ?_⟩
    have hy : P 1 _ := hn (fun k a => P (k + 1) a) (fun k a b hab ha => hstep (k + 1) a b hab ha) hx
    exact hstep 0 _ _ hyz hy

private theorem safe_and_post_of_forall_safeRetN {prog : Program} {ext : ExtHandler}
    {Phi : Val → Mem → OSState → Prop} {s0 : RunState}
    (hall : ∀ n, SafeRetN prog ext Phi n s0) :
    SafeRel prog ext s0 ∧
    ∀ rv m' os', Star (StmtRel prog ext) s0 (.returned rv m' os') → Phi rv m' os' := by
  constructor
  · intro s' hstar
    obtain ⟨n, hn⟩ := star_len hstar
    have h0 := hn (SafeRetN prog ext Phi) (fun _ _ _ hstep ha => ha.2.2.2 _ hstep) (hall n)
    exact ⟨h0.1.1, h0.1.2, h0.2.2⟩
  · intro rv m' os' hstar
    obtain ⟨n, hn⟩ := star_len hstar
    have h0 := hn (SafeRetN prog ext Phi) (fun _ _ _ hstep ha => ha.2.2.2 _ hstep) (hall n)
    exact h0.2.1 rv m' os' rfl

/-! ## 2. Unified DSL `SpecPred` Soundness Bridge -/

private theorem valAsInt_toAbsVal_iff {sv : Val} {av : AbsVal}
    (hto : toAbsVal sv = some av) :
    (Eval.valAsInt? sv).map (·.2) = (PureEval.asInt? av).map (·.2) := by
  cases sv <;> simp only [toAbsVal] at hto <;> try cases hto
  all_goals simp [Eval.valAsInt?, PureEval.asInt?]

private theorem list_getElem?_mapM_toAbsVal {sargs : List Val} {aargs : List AbsVal}
    (hmap : sargs.mapM toAbsVal = some aargs) (idx : Nat) :
    (sargs[idx]?).bind (fun v => (Eval.valAsInt? v).map (·.2)) =
    (aargs[idx]?).bind (fun v => (PureEval.asInt? v).map (·.2)) := by
  induction sargs generalizing aargs idx with
  | nil => cases hmap; rfl
  | cons s ss ih =>
    simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at hmap
    cases hs : toAbsVal s with
    | none => simp [hs] at hmap
    | some a =>
      simp only [hs] at hmap
      cases hss : ss.mapM toAbsVal with
      | none => simp [hss] at hmap
      | some as =>
        simp only [hss, Option.some.injEq] at hmap
        subst hmap
        cases idx with
        | zero => exact valAsInt_toAbsVal_iff hs
        | succ i' => exact ih hss i'

private theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.length = ys.length
  | [], ys, h => by cases h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some a =>
      simp only [hx] at h
      cases hxs : xs.mapM f with
      | none => simp [hxs] at h
      | some as =>
        simp only [hxs, Option.some.injEq] at h
        subst h
        simp [mapM_length hxs]

private theorem evalSpecInt_eq {sargs : List Val} {aargs : List AbsVal}
    {sret? : Option Val} {aret? : Option AbsVal}
    (hargs : sargs.mapM toAbsVal = some aargs)
    (hret : match sret?, aret? with
      | none, none => True
      | some sv, some av => toAbsVal sv = some av
      | _, _ => False) :
    ∀ t : SpecTerm, evalSpecInt? sargs sret? t = PureEval.evalSpecInt? aargs aret? t
  | .param idx _ => list_getElem?_mapM_toAbsVal hargs idx
  | .ret => by
    cases sret? with
    | none =>
      cases aret? with
      | none => rfl
      | some _ => cases hret
    | some sv =>
      cases aret? with
      | none => cases hret
      | some av => exact valAsInt_toAbsVal_iff hret
  | .intLit _ => rfl
  | .nullPtr => rfl
  | .add a b => by simp [evalSpecInt?, PureEval.evalSpecInt?, evalSpecInt_eq hargs hret a, evalSpecInt_eq hargs hret b]
  | .sub a b => by simp [evalSpecInt?, PureEval.evalSpecInt?, evalSpecInt_eq hargs hret a, evalSpecInt_eq hargs hret b]
  | .mul a b => by simp [evalSpecInt?, PureEval.evalSpecInt?, evalSpecInt_eq hargs hret a, evalSpecInt_eq hargs hret b]

private theorem toAbsVal_specPtrOnly_iff {sv : Val} {av : AbsVal}
    (hto : toAbsVal sv = some av) :
    (match some sv with
     | some .null => some Val.null
     | some (.ptr b o s) => some (Val.ptr b o s)
     | some (.fnPtr sym sig) => some (Val.fnPtr sym sig)
     | _ => none).bind toAbsVal =
    (match some av with
     | some .null => some AbsVal.null
     | some (.ptr b o lo hi) => some (AbsVal.ptr b o lo hi)
     | some (.fnPtr sym sig) => some (AbsVal.fnPtr sym sig)
     | _ => none) := by
  cases sv <;> simp only [toAbsVal] at hto <;> try cases hto
  all_goals rfl

private theorem evalSpecPtrOnly_bind_toAbsVal {sargs : List Val} {aargs : List AbsVal}
    {sret? : Option Val} {aret? : Option AbsVal}
    (hargs : sargs.mapM toAbsVal = some aargs)
    (hret : match sret?, aret? with
      | none, none => True
      | some sv, some av => toAbsVal sv = some av
      | _, _ => False) :
    ∀ t : SpecTerm, (evalSpecPtrOnly? sargs sret? t).bind toAbsVal = PureEval.evalSpecPtrOnly? aargs aret? t
  | .param idx _ => by
    induction sargs generalizing aargs idx with
    | nil => cases hargs; rfl
    | cons s ss ih =>
      simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at hargs
      cases hs : toAbsVal s with
      | none => simp [hs] at hargs
      | some a =>
        simp only [hs] at hargs
        cases hss : ss.mapM toAbsVal with
        | none => simp [hss] at hargs
        | some as =>
          simp only [hss, Option.some.injEq] at hargs
          subst hargs
          cases idx with
          | zero =>
            simp only [evalSpecPtrOnly?, evalSpecPtr?, PureEval.evalSpecPtrOnly?, List.getElem?_cons_zero]
            exact toAbsVal_specPtrOnly_iff hs
          | succ i' => exact ih hss i'
  | .ret => by
    cases sret? with
    | none =>
      cases aret? with
      | none => rfl
      | some _ => cases hret
    | some sv =>
      cases aret? with
      | none => cases hret
      | some av =>
        simp only [evalSpecPtrOnly?, evalSpecPtr?, PureEval.evalSpecPtrOnly?]
        exact toAbsVal_specPtrOnly_iff hret
  | .nullPtr => rfl
  | .intLit _ | .add _ _ | .sub _ _ | .mul _ _ => rfl

private theorem evalSpecPtrOnly_toAbsVal_some {sargs : List Val} {aargs : List AbsVal}
    {sret? : Option Val} {aret? : Option AbsVal}
    (hargs : sargs.mapM toAbsVal = some aargs)
    (hret : match sret?, aret? with
      | none, none => True
      | some sv, some av => toAbsVal sv = some av
      | _, _ => False) {t : SpecTerm} :
    (∀ sp, evalSpecPtrOnly? sargs sret? t = some sp →
      ∃ ap, toAbsVal sp = some ap ∧ PureEval.evalSpecPtrOnly? aargs aret? t = some ap) ∧
    (∀ ap, PureEval.evalSpecPtrOnly? aargs aret? t = some ap →
      ∃ sp, toAbsVal sp = some ap ∧ evalSpecPtrOnly? sargs sret? t = some sp) := by
  have heq := evalSpecPtrOnly_bind_toAbsVal hargs hret t
  constructor
  · intro sp hsp
    rw [hsp] at heq
    cases sp with
    | null => exact ⟨.null, rfl, heq.symm⟩
    | ptr b o s => exact ⟨.ptr b o.toInt s.lo s.hi, rfl, heq.symm⟩
    | fnPtr sym sig => exact ⟨.fnPtr sym sig, rfl, heq.symm⟩
    | void | bool _ | int _ _ | flt _ | undef | agg _ =>
      simp only [evalSpecPtrOnly?] at hsp
      split at hsp <;> cases hsp
  · intro ap hap
    rw [hap] at heq
    cases hsp : evalSpecPtrOnly? sargs sret? t with
    | none => simp [hsp] at heq
    | some sp =>
      rw [hsp] at heq
      exact ⟨sp, heq, rfl⟩

private theorem specPtrEq_toAbsVal_iff {sp1 sp2 : Val} {ap1 ap2 : AbsVal}
    (h1 : toAbsVal sp1 = some ap1) (h2 : toAbsVal sp2 = some ap2) :
    specPtrEq sp1 sp2 ↔ PureEval.specPtrEq ap1 ap2 := by
  cases sp1 <;> cases sp2 <;> simp only [toAbsVal] at h1 h2 <;> try cases h1 <;> try cases h2
  all_goals simp only [specPtrEq, PureEval.specPtrEq]
  case ptr.ptr b1 o1 s1 b2 o2 s2 =>
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, ho⟩
      refine ⟨rfl, Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ?_)⟩
      have h1lt := o1.toBitVec.isLt
      have h2lt := o2.toBitVec.isLt
      simp only [Int64.toInt, BitVec.toInt] at ho
      split at ho <;> split at ho <;> omega

private theorem roBytes_of_readBytes_stack {m : Mem} {b : BlockId} {off : Int64} {sub : SubObj}
    {n : Nat} {raw : List MemByte} {blk : Block}
    (hblk : m.blocks b = some blk) (hdom : blk.domain = .stack)
    (hrd : m.readBytes b off sub n = some raw) :
    ∃ (hlen : raw.length = n),
      ∀ k (hk : k < n), (Heaplet.ofStackSnapshot m).roBytes (b, off.toInt.toNat + k) = some (raw[k]'(hlen ▸ hk)) := by
  unfold Mem.readBytes at hrd
  simp only [hblk, bind, Option.bind, guard, pure, Pure.pure] at hrd
  by_cases hsub : Mem.inSubBounds blk sub off n = true
  · simp only [hsub, ↓reduceIte, Option.some.injEq] at hrd
    subst hrd
    simp only [Mem.inSubBounds, Bool.and_eq_true, decide_eq_true_eq] at hsub
    refine ⟨by simp, fun k hk => ?_⟩
    have hlt : off.toInt.toNat + k < blk.size := by omega
    simp only [Heaplet.ofStackSnapshot, hblk, hdom, hlt, List.getElem_map, List.getElem_range]
    rfl
  · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hrd; cases hrd

private theorem roBytes_of_strlenAt_stack {m : Mem} {b : BlockId} {off : Int64} {sub : SubObj}
    {slen : Nat} {blk : Block}
    (hblk : m.blocks b = some blk) (hdom : blk.domain = .stack)
    (hlen : m.strlenAt b off sub = some slen) :
    (∀ j, j < slen → ∃ ch : UInt8, ch ≠ 0 ∧ (Heaplet.ofStackSnapshot m).roBytes (b, off.toInt.toNat + j) = some (.byte ch)) ∧
    (Heaplet.ofStackSnapshot m).roBytes (b, off.toInt.toNat + slen) = some (.byte 0) := by
  unfold Mem.strlenAt at hlen
  simp only [hblk, bind, Option.bind, guard, pure, Pure.pure] at hlen
  by_cases hbounds : (decide (0 ≤ off.toInt) &&
      decide (sub.lo ≤ off.toInt.toNat ∧ off.toInt.toNat ≤ sub.hi ∧ sub.hi ≤ blk.size)) = true
  · simp only [hbounds, ↓reduceIte] at hlen
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
    have hgo : ∀ i len,
        Mem.strlenAt.go sub blk off.toInt.toNat i = some len →
        off.toInt.toNat ≤ i →
        i ≤ off.toInt.toNat + len ∧
        off.toInt.toNat + len < sub.hi ∧
        (∀ j, i ≤ j → j < off.toInt.toNat + len → ∃ ch : UInt8, ch ≠ 0 ∧ blk.bytes j = .byte ch) ∧
        blk.bytes (off.toInt.toNat + len) = .byte 0 := by
      intro i
      induction hk : sub.hi - i generalizing i with
      | zero =>
        intro len hg _
        unfold Mem.strlenAt.go at hg
        have hnot : ¬ (i < sub.hi) := by omega
        simp [hnot] at hg
      | succ d ih =>
        intro len hg hle
        unfold Mem.strlenAt.go at hg
        have hlt : i < sub.hi := by omega
        simp only [hlt, ↓reduceDIte] at hg
        cases hbi : blk.bytes i with
        | byte ch =>
          rw [hbi] at hg
          split at hg
          · rename_i heq0
            simp only [Option.some.injEq] at hg
            have heq : off.toInt.toNat + len = i := by omega
            refine ⟨by omega, by omega, fun j h1 h2 => by omega, by rw [heq, hbi, heq0]⟩
          · rename_i ch' hne0 heq'
            have hchEq : ch = ch' := MemByte.byte.inj heq'
            subst hchEq
            obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1) (by omega) len hg (by omega)
            refine ⟨by omega, h2, fun j hj1 hj2 => ?_, h4⟩
            by_cases hji : j = i
            · subst hji; exact ⟨ch, hne0, hbi⟩
            · exact h3 j (by omega) hj2
          · cases hg
        | undef | bits _ _ | ptrFrag _ _ _ _ | fnFrag _ _ _ => simp [hbi] at hg
    obtain ⟨_, hhi, hnon0, hnul⟩ := hgo off.toInt.toNat slen hlen (Nat.le_refl _)
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨ch, hne, hby⟩ := hnon0 (off.toInt.toNat + j) (Nat.le_add_right _ _) (by omega)
      have hltBlk : off.toInt.toNat + j < blk.size := by omega
      refine ⟨ch, hne, ?_⟩
      simp only [Heaplet.ofStackSnapshot, hblk, hdom, hltBlk, hby]
      rfl
    · have hltBlk : off.toInt.toNat + slen < blk.size := by omega
      simp only [Heaplet.ofStackSnapshot, hblk, hdom, hltBlk, hnul]
      rfl
  · simp only [hbounds, Bool.false_eq_true, ↓reduceIte] at hlen; cases hlen

/-- Real `roBytes`-backed `posix_argv` resource (rejects `NULL` and frame-protects every
`argv[0..argc]` pointer and `argv[i]` NUL-terminated C string). -/
private def c99PosixArgv (args : List AbsVal) (argcT argvT : SpecTerm) : IProp Heaplet :=
  fun h =>
    ∃ (argc : Int) (b : BlockId) (off : Int64) (sub : SubObj),
      PureEval.evalSpecInt? args none argcT = some argc ∧
      0 ≤ argc ∧
      PureEval.evalSpecPtrOnly? args none argvT = some (.ptr b off.toInt sub.lo sub.hi) ∧
      (∀ i : Nat, i < argc.toNat →
        ∃ (raw : List MemByte) (sb : BlockId) (soff : Int64) (ssub : SubObj) (slen : Nat) (hrlen : raw.length = 8),
          (∀ k (hk : k < 8), h.roBytes (b, (Int64.ofInt (off.toInt + (i * 8 : Int))).toInt.toNat + k) = some (raw[k]'(hrlen ▸ hk))) ∧
          Mem.decodePtr raw = some (.ptr sb soff ssub) ∧
          (∀ j, j < slen → ∃ ch : UInt8, ch ≠ 0 ∧ h.roBytes (sb, soff.toInt.toNat + j) = some (.byte ch)) ∧
          h.roBytes (sb, soff.toInt.toNat + slen) = some (.byte 0)) ∧
      (∃ (raw : List MemByte) (hrlen : raw.length = 8),
        (∀ k (hk : k < 8), h.roBytes (b, (Int64.ofInt (off.toInt + (argc.toNat * 8 : Int))).toInt.toNat + k) = some (raw[k]'(hrlen ▸ hk))) ∧
        Mem.decodePtr raw = some .null)

private def c99SpecPred (args : List AbsVal) (ret? : Option AbsVal) : SpecProp → IProp Heaplet
  | .tt => fun _ => True
  | .ff => fun _ => False
  | .and p q => fun h => c99SpecPred args ret? p h ∧ c99SpecPred args ret? q h
  | .eq a b => fun _ => PureEval.evalPureSpec args ret? (.eq a b)
  | .ne a b => fun _ => PureEval.evalPureSpec args ret? (.ne a b)
  | .lt a b => fun _ => PureEval.evalPureSpec args ret? (.lt a b)
  | .le a b => fun _ => PureEval.evalPureSpec args ret? (.le a b)
  | .gt a b => fun _ => PureEval.evalPureSpec args ret? (.gt a b)
  | .ge a b => fun _ => PureEval.evalPureSpec args ret? (.ge a b)
  | .posixArgv argcT argvT =>
      match ret? with
      | none => c99PosixArgv args argcT argvT
      | some _ => fun _ =>
          ∀ (m : Mem) (sargs : List Val) (sret? : Option Val),
            sargs.mapM toAbsVal = some args →
            (match sret?, ret? with
             | some sv, some av => toAbsVal sv = some av
             | _, _ => False) →
            interpSpecProp m sargs sret? (.posixArgv argcT argvT)
  | p => fun _ =>
      ret?.isSome = true →
      ∀ (m : Mem) (sargs : List Val) (sret? : Option Val),
        sargs.mapM toAbsVal = some args →
        (match sret?, ret? with
         | some sv, some av => toAbsVal sv = some av
         | _, _ => False) →
        interpSpecProp m sargs sret? p

private theorem c99SpecPred_of_entry {m : Mem} {sargs : List Val} {aargs : List AbsVal}
    (hargs : sargs.mapM toAbsVal = some aargs) :
    ∀ p, interpSpecProp m sargs none p → c99SpecPred aargs none p (Heaplet.ofStackSnapshot m)
  | .tt, _ => trivial
  | .ff, h => h
  | .and p q, ⟨hp, hq⟩ => ⟨c99SpecPred_of_entry hargs p hp, c99SpecPred_of_entry hargs q hq⟩
  | .eq a b, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    rcases h with ⟨ia, ib, ha, hb, heq⟩ | ⟨pa, pb, ha, hb, hpeq⟩
    · left
      rw [evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a] at ha
      rw [evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] at hb
      exact ⟨ia, ib, ha, hb, heq⟩
    · right
      obtain ⟨apa, hta, ha'⟩ := (evalSpecPtrOnly_toAbsVal_some (sret? := none) (aret? := none) hargs trivial).1 pa ha
      obtain ⟨apb, htb, hb'⟩ := (evalSpecPtrOnly_toAbsVal_some (sret? := none) (aret? := none) hargs trivial).1 pb hb
      exact ⟨apa, apb, ha', hb', (specPtrEq_toAbsVal_iff hta htb).mp hpeq⟩
  | .ne a b, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    rcases h with ⟨ia, ib, ha, hb, hne⟩ | ⟨pa, pb, ha, hb, hpne⟩
    · left
      rw [evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a] at ha
      rw [evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] at hb
      exact ⟨ia, ib, ha, hb, hne⟩
    · right
      obtain ⟨apa, hta, ha'⟩ := (evalSpecPtrOnly_toAbsVal_some (sret? := none) (aret? := none) hargs trivial).1 pa ha
      obtain ⟨apb, htb, hb'⟩ := (evalSpecPtrOnly_toAbsVal_some (sret? := none) (aret? := none) hargs trivial).1 pb hb
      exact ⟨apa, apb, ha', hb', fun heq => hpne ((specPtrEq_toAbsVal_iff hta htb).mpr heq)⟩
  | .lt a b, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    simpa [interpSpecProp, evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a,
      evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] using h
  | .le a b, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    simpa [interpSpecProp, evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a,
      evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] using h
  | .gt a b, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    simpa [interpSpecProp, evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a,
      evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] using h
  | .ge a b, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec]
    simpa [interpSpecProp, evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial a,
      evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial b] using h
  | .posixArgv argcT argvT, h => by
    rcases h with ⟨argc, b, off, sub, ablk, hargc, hge, hargv, hablk, hadom, helems, hterm⟩
    have hargc' : PureEval.evalSpecInt? aargs none argcT = some argc := by
      rwa [← evalSpecInt_eq (sret? := none) (aret? := none) hargs trivial argcT]
    have hargvOnly : evalSpecPtrOnly? sargs none argvT = some (.ptr b off sub) := by
      simp [evalSpecPtrOnly?, hargv]
    obtain ⟨ap, htoP, hargv'⟩ :=
      (evalSpecPtrOnly_toAbsVal_some (sret? := none) (aret? := none) hargs trivial).1 (.ptr b off sub) hargvOnly
    simp only [toAbsVal, Option.some.injEq] at htoP
    subst htoP
    refine ⟨argc, b, off, sub, hargc', hge, hargv', ?_, ?_⟩
    · intro i hi
      obtain ⟨raw, sb, soff, ssub, slen, sblk, hrd, hdec, hsblk, hsdom, hlen⟩ := helems i hi
      obtain ⟨hrlen, hrb⟩ := roBytes_of_readBytes_stack hablk hadom hrd
      obtain ⟨hsnon0, hsnul⟩ := roBytes_of_strlenAt_stack hsblk hsdom hlen
      exact ⟨raw, sb, soff, ssub, slen, hrlen, hrb, hdec, hsnon0, hsnul⟩
    · obtain ⟨raw, hrd, hdec⟩ := hterm
      obtain ⟨hrlen, hrb⟩ := roBytes_of_readBytes_stack hablk hadom hrd
      exact ⟨raw, hrlen, hrb, hdec⟩
  | .or _ _, _ | .not _, _ | .imp _ _, _
  | .readable _ _, _ | .writable _ _, _ | .cstr _, _ => fun hsome => by cases hsome

private theorem c99SpecPred_to_post {m : Mem} {sargs : List Val} {aargs : List AbsVal}
    {srv : Val} {arv : AbsVal}
    (hargs : sargs.mapM toAbsVal = some aargs) (hret : toAbsVal srv = some arv) :
    ∀ p h, c99SpecPred aargs (some arv) p h → interpSpecProp m sargs (some srv) p
  | .tt, _, _ => trivial
  | .ff, _, h => h
  | .and p q, h, ⟨hp, hq⟩ => ⟨c99SpecPred_to_post hargs hret p h hp, c99SpecPred_to_post hargs hret q h hq⟩
  | .eq a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    rcases h with ⟨ia, ib, ha, hb, heq⟩ | ⟨apa, apb, ha, hb, hpeq⟩
    · left
      rw [← evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a] at ha
      rw [← evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] at hb
      exact ⟨ia, ib, ha, hb, heq⟩
    · right
      obtain ⟨spa, hta, ha'⟩ := (evalSpecPtrOnly_toAbsVal_some (sret? := some srv) (aret? := some arv) hargs hret).2 apa ha
      obtain ⟨spb, htb, hb'⟩ := (evalSpecPtrOnly_toAbsVal_some (sret? := some srv) (aret? := some arv) hargs hret).2 apb hb
      exact ⟨spa, spb, ha', hb', (specPtrEq_toAbsVal_iff hta htb).mpr hpeq⟩
  | .ne a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    rcases h with ⟨ia, ib, ha, hb, hne⟩ | ⟨apa, apb, ha, hb, hpne⟩
    · left
      rw [← evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a] at ha
      rw [← evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] at hb
      exact ⟨ia, ib, ha, hb, hne⟩
    · right
      obtain ⟨spa, hta, ha'⟩ := (evalSpecPtrOnly_toAbsVal_some (sret? := some srv) (aret? := some arv) hargs hret).2 apa ha
      obtain ⟨spb, htb, hb'⟩ := (evalSpecPtrOnly_toAbsVal_some (sret? := some srv) (aret? := some arv) hargs hret).2 apb hb
      exact ⟨spa, spb, ha', hb', fun heq => hpne ((specPtrEq_toAbsVal_iff hta htb).mp heq)⟩
  | .lt a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    simpa [interpSpecProp, evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a,
      evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] using h
  | .le a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    simpa [interpSpecProp, evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a,
      evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] using h
  | .gt a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    simpa [interpSpecProp, evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a,
      evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] using h
  | .ge a b, _, h => by
    simp only [c99SpecPred, PureEval.evalPureSpec] at h
    simpa [interpSpecProp, evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret a,
      evalSpecInt_eq (sret? := some srv) (aret? := some arv) hargs hret b] using h
  | .posixArgv _ _, _, h => h m sargs (some srv) hargs hret
  | .or _ _, _, h | .not _, _, h | .imp _ _, _, h
  | .readable _ _, _, h | .writable _ _, _, h | .cstr _, _, h => h rfl m sargs (some srv) hargs hret

private theorem c99SpecPred_pure_elim {args : List AbsVal} {ret? : Option AbsVal} :
    ∀ p h, c99SpecPred args ret? p h → PureEval.evalPureSpec args ret? p
  | .tt, _, _ => trivial
  | .ff, _, h => h
  | .and p q, h, ⟨hp, hq⟩ => ⟨c99SpecPred_pure_elim p h hp, c99SpecPred_pure_elim q h hq⟩
  | .eq _ _, _, h | .ne _ _, _, h | .lt _ _, _, h
  | .le _ _, _, h | .gt _ _, _, h | .ge _ _, _, h => h
  | .or _ _, _, _ | .not _, _, _ | .imp _ _, _, _
  | .readable _ _, _, _ | .writable _ _, _, _ | .cstr _, _, _
  | .posixArgv _ _, _, _ => trivial

/-! ## 3. Concrete Heaplet-Framed StmtRel-Indexed Weakest Precondition -/

def c99IsRoCStr (v : AbsVal) (bs : List UInt8) : IProp Heaplet :=
  fun h => ∃ b, v = .ptr b 0 0 (bs.length + 1) ∧ h = Heaplet.ofRoStr b bs

/-- A summary of an external that installs signal handlers (`isSigExt`) only covers calls that
leave an empty handler table empty, so the logic stays within `NoSig` states. -/
def c99SigTblKept (ext : ExtHandler) (name : String) (S : FnSummary Heaplet) : Prop :=
  isSigExt name = true →
    ∀ (sargs : List Val) (aargs : List AbsVal) (h : Heaplet) (m : Mem) (os : OSState) (rv : Val) (m' : Mem) (os' : OSState),
      sargs.mapM toAbsVal = some aargs → S.pre aargs h → ext name sargs m os (.ok rv m' os') →
      os.sigHandlers = [] → os'.sigHandlers = []

theorem c99SigTblKept_of_not_sig {ext : ExtHandler} {name : String} {S : FnSummary Heaplet}
    (h : isSigExt name = false) : c99SigTblKept ext name S :=
  fun hs => by rw [h] at hs; cases hs

def c99ExtValid (ext : ExtHandler) (name : String) (S : FnSummary Heaplet) : Prop :=
  isVaBuiltin name = false ∧
  c99SigTblKept ext name S ∧
  ∀ (globals : GlobalAddrEnv) (sargs : List Val) (aargs : List AbsVal) (h F : Heaplet) (m : Mem) (os : OSState),
    sargs.mapM toAbsVal = some aargs →
    S.pre aargs h →
    Heaplet.compat h F →
    Heaplet.Holds globals m (Heaplet.op h F) →
    (∃ out, ext name sargs m os out) ∧
    (∀ out, ext name sargs m os out →
      ∃ rv av h' m' os',
        out = .ok rv m' os' ∧
        toAbsVal rv = some av ∧
        S.post aargs av h' ∧
        Heaplet.compat h' F ∧
        Heaplet.Holds globals m' (Heaplet.op h' F) ∧
        m'.stackDepth = m.stackDepth ∧
        m.nextBlock ≤ m'.nextBlock ∧
        (∀ b bs, m.hasRoCStr b bs → m'.hasRoCStr b bs))

def c99ExtValidExit (ext : ExtHandler) (name : String)
    (_ptys : List CTy) (_rty : CTy) (_va : Bool) (pre : List AbsVal → IProp Heaplet) : Prop :=
  isVaBuiltin name = false ∧
  ∀ (globals : GlobalAddrEnv) (sargs : List Val) (aargs : List AbsVal) (h F : Heaplet) (m : Mem) (os : OSState),
    sargs.mapM toAbsVal = some aargs →
    pre aargs h →
    Heaplet.compat h F →
    Heaplet.Holds globals m (Heaplet.op h F) →
    (∃ out, ext name sargs m os out) ∧
    (∀ out, ext name sargs m os out → ∃ c m' os', out = .exit c m' os')

private def c99WP (ext : ExtHandler) (prog : Program) (fn : FnDef)
    (s : Stmt) (Q : Assert Heaplet) (R : AbsVal → IProp Heaplet) (env : AbsEnv) : IProp Heaplet :=
  fun h =>
    ∀ (n : Nat) (F : Heaplet) (Phi : Val → Mem → OSState → Prop)
      (fr : Frame) (rest : List Frame) (globals : GlobalAddrEnv) (m : Mem) (os : OSState),
      (fr.fnSym = fn.sym ∧ fr.retCb? = none) →
      fr.retTy = fn.retTy →
      (∀ x, fr.localTys[x]? = (fnLocalTys fn).lookup x) →
      (∀ x ∈ fr.stackBlks, x < m.nextBlock) →
      rest.length < m.stackDepth →
      (Eval.StaticInitOk prog m ∧ NoSig os) →
      EnvAgree env fr.locals →
      AddrEnvAgree env fr.addrLocals →
      Heaplet.compat h F →
      Heaplet.Holds globals m (Heaplet.op h F) →
      (∀ k fr' env' h' m' os', k ≤ n →
        (fr'.fnSym = fn.sym ∧ fr'.retCb? = none) → fr'.retTy = fn.retTy →
        (∀ x, fr'.localTys[x]? = (fnLocalTys fn).lookup x) →
        fr'.stackBlks = fr.stackBlks → fr'.addrLocals = fr.addrLocals →
        fr'.retDst? = fr.retDst? → fr'.rest = fr.rest →
        m.nextBlock ≤ m'.nextBlock →
        rest.length < m'.stackDepth →
        (Eval.StaticInitOk prog m' ∧ NoSig os') →
        EnvAgree env' fr'.locals →
        AddrEnvAgree env' fr'.addrLocals →
        Q env' h' → Heaplet.compat h' F → Heaplet.Holds globals m' (Heaplet.op h' F) →
        SafeRetN prog ext Phi k (.running .skip (fr' :: rest) globals m' os')) →
      (∀ k rv av h' m' os', k ≤ n →
        m.nextBlock ≤ m'.nextBlock →
        rest.length < m'.stackDepth →
        (Eval.StaticInitOk prog m' ∧ NoSig os') →
        toAbsVal rv = some av →
        R av h' → Heaplet.compat h' F → Heaplet.Holds globals m' (Heaplet.op h' F) →
        match rest with
        | [] => Phi rv (m'.freeStack fr.stackBlks).popFrame os'
        | caller :: rs =>
          match fr.retDst? with
          | none =>
            SafeRetN prog ext Phi k
              (.running .skip (caller :: rs) globals (m'.freeStack fr.stackBlks).popFrame os')
          | some d =>
            (∃ loc', Eval.setLocalTyped caller.localTys caller.locals d rv = some loc') ∧
            ∀ loc', Eval.setLocalTyped caller.localTys caller.locals d rv = some loc' →
              SafeRetN prog ext Phi k
                (.running .skip ({ caller with locals := loc' } :: rs) globals (m'.freeStack fr.stackBlks).popFrame os')) →
      SafeRetN prog ext Phi n (.running s (fr :: rest) globals m os)

private def c99FnValid (ext : ExtHandler) (prog : Program)
    (sym : SymRef) (S : FnSummary Heaplet) : Prop :=
  ∃ fn, prog.findFn? sym = some fn ∧
    S.variadic = fn.variadic ∧
    fn.locals.all (fun d => !d.isAddressTaken) = true ∧
    S.paramTys = fn.params.map (·.2) ∧
    S.retTy = fn.retTy ∧
    ∀ args, (if fn.variadic then fn.params.length ≤ args.length else args.length = fn.params.length) →
      (∀ t v, (t, v) ∈ (fn.params.map (·.2)).zip (args.take fn.params.length) → PureEval.evalCast t v = some v) →
      let initEnv : AbsEnv := AbsEnv.ofFn (fun name => ((fn.params.map (·.1)).zip (args.take fn.params.length)).lookup name)
      IProp.entails (S.pre args)
        (c99WP ext prog fn fn.body
          (fun _ => if fn.retTy.isVoid then S.post args .void else fun _ => False)
          (S.post args) initEnv)

private theorem allocStackLocals_none_taken {tags : TypeEnv} {m : Mem} {base : Nat → UInt64}
    {idx : Nat} {ds : List LocalDecl} {env : LocalAddrEnv} {blks : List BlockId}
    (hnone : ds.all (fun d => !d.isAddressTaken) = true) :
    allocStackLocals tags m base idx ds env blks = some (env, blks, m) := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hnone
    simp only [allocStackLocals, hnone.1, ↓reduceIte]
    exact ih hnone.2

private theorem staticInitOk_pushFrame {prog : Program} {m : Mem} {os : OSState}
    (h : Eval.StaticInitOk prog m ∧ NoSig os) :
    Eval.StaticInitOk prog { m with stackDepth := m.stackDepth + 1 } ∧ NoSig os := h

private theorem staticInitOk_popFreeNil {prog : Program} {m : Mem} {os : OSState}
    (h : Eval.StaticInitOk prog m ∧ NoSig os) :
    Eval.StaticInitOk prog (m.freeStack []).popFrame ∧ NoSig os := by
  refine ⟨?_, h.2⟩
  have h := h.1
  have h1 : m.freeStack [] = m := by cases m; simp [Mem.freeStack, Mem.freeStackArr]
  rw [h1]
  exact h

private theorem localTyEnvOfList_getElem? (ps : List (String × CTy)) (x : String) :
    (Eval.localTyEnvOfList ps)[x]? = ps.lookup x := by
  unfold Eval.localTyEnvOfList
  rw [foldl_insertIfNew_getElem?]
  simp [Option.or]

private theorem lookup_append_eq {α : Type} :
    ∀ (xs ys : List (String × α)) (x : String),
      (xs ++ ys).lookup x = match xs.lookup x with | some v => some v | none => ys.lookup x
  | [], _, _ => rfl
  | (k, v) :: rest, ys, x => by
    simp only [List.cons_append, List.lookup_cons]
    by_cases hxk : (x == k) = true
    · simp [hxk]
    · simp only [hxk]
      exact lookup_append_eq rest ys x

private theorem pushLocalTys_getElem? (decls : List LocalDecl) (tys : LocalTyEnv) (x : String) :
    (Eval.pushLocalTys decls tys)[x]? =
      match (decls.map (fun d => (d.name, d.ty))).lookup x with
      | some v => some v
      | none => tys[x]? := by
  induction decls with
  | nil => rfl
  | cons d rest ih =>
    simp only [Eval.pushLocalTys, List.foldr_cons, Std.TreeMap.getElem?_insert, List.map_cons, List.lookup_cons]
    by_cases hxd : x = d.name
    · subst hxd; simp [Std.ReflCmp.compare_self]
    · have hnc : compare d.name x ≠ .eq := fun h => hxd (Std.LawfulEqCmp.eq_of_compare h).symm
      have hbf : (x == d.name) = false := beq_false_of_ne hxd
      simp only [hnc, hbf, ↓reduceIte]
      exact ih

private theorem clearScopeLocals_getElem? (names : List String) (loc : LocalEnv) (x : String) :
    (Eval.clearScopeLocals names loc)[x]? = if x ∈ names then none else loc[x]? := by
  induction names generalizing loc with
  | nil => simp [Eval.clearScopeLocals]
  | cons n rest ih =>
    simp only [Eval.clearScopeLocals, List.foldl_cons] at ih ⊢
    rw [ih (loc.erase n), Std.TreeMap.getElem?_erase]
    by_cases hxn : x = n
    · subst hxn; simp [Std.ReflCmp.compare_self]
    · have hnc : compare n x ≠ .eq := fun h => hxn (Std.LawfulEqCmp.eq_of_compare h).symm
      simp [hxn, hnc]

private theorem restoreScopeLocals_getElem? (names : List String) (prev cur : LocalEnv) (x : String) :
    (Eval.restoreScopeLocals names prev cur)[x]? = if x ∈ names then prev[x]? else cur[x]? := by
  induction names generalizing cur with
  | nil => simp [Eval.restoreScopeLocals]
  | cons n rest ih =>
    simp only [Eval.restoreScopeLocals, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hxr : x ∈ rest
    · simp [hxr]
    · simp only [List.mem_cons, hxr, or_false, ↓reduceIte]
      cases hp : prev[n]? with
      | some v =>
        rw [Std.TreeMap.getElem?_insert]
        by_cases hxn : x = n
        · subst hxn; simp [Std.ReflCmp.compare_self, hp]
        · have hnc : compare n x ≠ .eq := fun h => hxn (Std.LawfulEqCmp.eq_of_compare h).symm
          simp [hxn, hnc]
      | none =>
        rw [Std.TreeMap.getElem?_erase]
        by_cases hxn : x = n
        · subst hxn; simp [Std.ReflCmp.compare_self, hp]
        · have hnc : compare n x ≠ .eq := fun h => hxn (Std.LawfulEqCmp.eq_of_compare h).symm
          simp [hxn, hnc]

private theorem envAgree_clearNames {env : AbsEnv} {locals : LocalEnv} (names : List String)
    (hag : EnvAgree env locals) :
    EnvAgree (env.clearVals names) (Eval.clearScopeLocals names locals) := by
  intro x v hv
  simp only [AbsEnv.clearVals] at hv
  by_cases hmem : x ∈ names
  · simp [hmem] at hv
  · simp only [List.contains_eq_mem, decide_eq_true_eq, hmem, ↓reduceIte] at hv
    obtain ⟨sv, hlk, hto⟩ := hag x v hv
    exact ⟨sv, by rw [clearScopeLocals_getElem?]; simp [hmem, hlk], hto⟩

private theorem envAgree_restoreScope {env envOut : AbsEnv} {prev cur : LocalEnv} (names : List String)
    (hagPrev : EnvAgree env prev) (hagCur : EnvAgree envOut cur) :
    EnvAgree (env.restoreScope envOut names)
      (Eval.restoreScopeLocals names prev cur) := by
  intro x v hv
  simp only [AbsEnv.restoreScope] at hv
  rw [restoreScopeLocals_getElem?]
  by_cases hmem : x ∈ names
  · have hcon : names.contains x = true := List.contains_iff_mem.mpr hmem
    simp only [hcon, ↓reduceIte] at hv
    simp only [hmem, ↓reduceIte]
    exact hagPrev x v hv
  · have hcon : names.contains x = false := by
      cases hc : names.contains x
      · rfl
      · exact False.elim (hmem (List.contains_iff_mem.mp hc))
    simp only [hcon, Bool.false_eq_true, ↓reduceIte] at hv
    simp only [hmem, ↓reduceIte]
    exact hagCur x v hv

private theorem hasRoCStr_of_strs {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet}
    {strs : List (List UInt8 × AbsVal)}
    (hholds : Heaplet.Holds globals m (Heaplet.op h F))
    (hstrs : ∀ bs v, (bs, v) ∈ strs → (@IProp.sep Heaplet _ (c99IsRoCStr v bs) (fun _ => True)) h) :
    ∀ bs v, (bs, v) ∈ strs → ∃ b, v = .ptr b 0 0 (bs.length + 1) ∧ m.hasRoCStr b bs := by
  intro bs v hmem
  obtain ⟨h1, h2, _, heq, ⟨b, rfl, rfl⟩, _⟩ := hstrs bs v hmem
  change h = Heaplet.op (Heaplet.ofRoStr b bs) h2 at heq
  refine ⟨b, rfl, hholds.2.2.2.1 b bs ?_⟩
  rw [heq]; simp [Heaplet.op, Heaplet.optOp, Heaplet.ofRoStr]

private theorem int64_eq_ofInt_toNat {o : Int64} (h : 0 ≤ o.toInt) :
    o = Int64.ofInt o.toInt.toNat := by
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toInt_eq
  have h1 : (Int64.ofInt (o.toInt.toNat : Int)).toBitVec = BitVec.ofInt 64 (o.toInt.toNat : Int) := rfl
  rw [h1, BitVec.toInt_ofInt]
  have hlt : o.toInt < 2 ^ 63 := o.toBitVec.toInt_lt
  have htoNat : (o.toInt.toNat : Int) = o.toInt := Int.toNat_of_nonneg h
  rw [htoNat]
  change o.toInt = Int.bmod o.toInt (2 ^ 64 : Nat)
  exact (Int.bmod_eq_of_le (by omega) (by omega)).symm

private theorem filter_not_contains_nil {α : Type} [BEq α] (xs : List α) :
    xs.filter (fun b => !([].contains b)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs _ => simp

private theorem filter_not_contains_singleton_of_not_mem (b : BlockId) (xs : List BlockId)
    (hnot : ∀ x ∈ xs, x ≠ b) :
    (b :: xs).filter (fun x => !([b].contains x)) = xs := by
  simp only [List.filter_cons, List.contains_cons, List.contains_nil, Bool.or_false,
    beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ b := hnot x (List.mem_cons_self ..)
    have hbf : (x == b) = false := beq_false_of_ne hne
    simp only [List.filter_cons, hbf, Bool.not_false, ↓reduceIte]
    exact congrArg (x :: ·) (ih (fun y hy => hnot y (List.mem_cons_of_mem _ hy)))

private theorem decodeVal_byte_ok {k : IntKind} (hk : k = .i8 ∨ k = .u8) (byte : UInt8) :
    decodeVal (.int k) [.byte byte] = some (.int k (BitVec.ofNat k.bits byte.toNat)) ∧
    toAbsVal (.int k (BitVec.ofNat k.bits byte.toNat)) =
      some (.int k (PureEval.normInt k (byte.toNat : Int))) := by
  rcases hk with rfl | rfl
  · constructor
    · simp only [decodeVal, CTy.unqual, Mem.decodeInt, IntKind.bytes, IntKind.bits,
        List.length_singleton, beq_self_eq_true, guard, pure, Pure.pure, ↓reduceIte, bind, Option.bind,
        Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or]
      rfl
    · simp [toAbsVal, PureEval.normInt, BitVec.ofInt_natCast]
  · constructor
    · simp only [decodeVal, CTy.unqual, Mem.decodeInt, IntKind.bytes, IntKind.bits,
        List.length_singleton, beq_self_eq_true, guard, pure, Pure.pure, ↓reduceIte, bind, Option.bind,
        Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or]
      rfl
    · simp [toAbsVal, PureEval.normInt, BitVec.ofInt_natCast]

private theorem encodeVal_byte_ok {k : IntKind} (hk : k = .i8 ∨ k = .u8)
    (bv : BitVec k.bits) {iv : Int} (hto : toAbsVal (.int k bv) = some (.int k iv)) :
    encodeVal (.int k) (.int k bv) = some [.byte (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)] := by
  rcases hk with rfl | rfl
  · simp only [toAbsVal, IntKind.signed, ↓reduceIte, Option.some.injEq, AbsVal.int.injEq, true_and] at hto
    subst hto
    have hbv : (BitVec.ofInt 8 bv.toInt).toNat = bv.toNat := by
      change (BitVec.ofInt IntKind.i8.bits bv.toInt).toNat = bv.toNat
      rw [BitVec.ofInt_toInt]
    have hlt : bv.toNat < 256 := bv.isLt
    change some [MemByte.byte (UInt8.ofNat ((bv.toNat >>> 0) % 256))] =
      some [MemByte.byte (UInt8.ofNat (BitVec.ofInt 8 bv.toInt).toNat)]
    rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt, hbv]
  · simp only [toAbsVal, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, AbsVal.int.injEq, true_and] at hto
    subst hto
    have hbv : (BitVec.ofInt 8 (bv.toNat : Int)).toNat = bv.toNat := by
      change (BitVec.ofInt IntKind.u8.bits (bv.toNat : Int)).toNat = bv.toNat
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
      simp
    have hlt : bv.toNat < 256 := bv.isLt
    change some [MemByte.byte (UInt8.ofNat ((bv.toNat >>> 0) % 256))] =
      some [MemByte.byte (UInt8.ofNat (BitVec.ofInt 8 (bv.toNat : Int)).toNat)]
    rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt, hbv]

private theorem evalCastMem_stackDepth (m : Mem) (d : Nat) (t : CTy) :
    Eval.evalCastMem { m with stackDepth := d } t = Eval.evalCastMem m t := by
  funext v; unfold Eval.evalCastMem; rfl

private theorem evalExpr_stackDepth {prog : Program} {loc : LocalEnv}
    {aloc : LocalAddrEnv} {globs : GlobalAddrEnv} {m : Mem} {d : Nat} :
    ∀ e : Expr, Eval.evalExpr prog loc aloc globs { m with stackDepth := d } e =
      Eval.evalExpr prog loc aloc globs m e
  | .intLit _ _ | .fltLit _ _ | .nullPtr _ | .var _ _
  | .addrOfLocal _ _ | .addrOfGlobal _ _ | .addrOfFn _ _ _ _ | .strLit _ | .vaArg _ _ => rfl
  | .unary _ a _ => by simp [Eval.evalExpr, evalExpr_stackDepth a]
  | .binary _ l r _ => by simp [Eval.evalExpr, evalExpr_stackDepth l, evalExpr_stackDepth r, Mem.blocks]
  | .ptrAdd b _ i => by simp [Eval.evalExpr, Eval.evalPtrAdd, evalExpr_stackDepth b, evalExpr_stackDepth i, Mem.blocks]
  | .ptrDiff l r _ => by simp [Eval.evalExpr, evalExpr_stackDepth l, evalExpr_stackDepth r, Mem.blocks]
  | .fieldAddr b _ _ => by simp [Eval.evalExpr, evalExpr_stackDepth b, Mem.blocks]
  | .cast t a => by
    have ih := evalExpr_stackDepth (prog := prog) (loc := loc) (aloc := aloc) (globs := globs) (m := m) (d := d) a
    cases a with
    | cast tc inner =>
      cases tc with
      | int k => simp [Eval.evalExpr, evalExpr_stackDepth inner, evalCastMem_stackDepth, Mem.blocks]
      | void | bool | flt _ | ptr _ | fnPtr _ _ _ | array _ _ | structTy _ | unionTy _ | const_ _ =>
        change (Eval.evalExpr prog loc aloc globs { m with stackDepth := d } _).bind (Eval.evalCastMem { m with stackDepth := d } t) =
               (Eval.evalExpr prog loc aloc globs m _).bind (Eval.evalCastMem m t)
        rw [ih, evalCastMem_stackDepth]
    | fltLit _ _ | nullPtr _ | addrOfFn _ _ _ _ | vaArg _ _ => simp [Eval.evalExpr, evalCastMem_stackDepth]
    | intLit _ _ | var _ _ | addrOfLocal _ _ | addrOfGlobal _ _
    | strLit _ | unary _ _ _ | binary _ _ _ _ | ptrAdd _ _ _ | ptrDiff _ _ _
    | fieldAddr _ _ _ =>
      change (Eval.evalExpr prog loc aloc globs { m with stackDepth := d } _).bind (Eval.evalCastMem { m with stackDepth := d } t) =
             (Eval.evalExpr prog loc aloc globs m _).bind (Eval.evalCastMem m t)
      rw [ih, evalCastMem_stackDepth]

private theorem evalGlobalInit_stackDepth_aux {prog : Program} {globs : GlobalAddrEnv} {m : Mem} {d : Nat} :
    ∀ (sz : Nat) (ty : CTy) (gi : GlobalInit), sizeOf gi ≤ sz →
      Eval.evalGlobalInit prog globs { m with stackDepth := d } ty gi =
      Eval.evalGlobalInit prog globs m ty gi := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    have hArr : ∀ (elemTy : CTy) (n : Nat) (g : GlobalInit), sizeOf g ≤ sz →
        Eval.evalArrayInit prog globs { m with stackDepth := d } elemTy n g =
        Eval.evalArrayInit prog globs m elemTy n g := by
      intro elemTy n
      induction n with
      | zero => intro _ _; simp [Eval.evalArrayInit]
      | succ n ihn =>
        intro g hg
        cases g with
        | cons g0 gs =>
          simp only [Eval.evalArrayInit, bind, Option.bind, pure, Pure.pure]
          have h1 : sizeOf g0 < sz := by simp only [GlobalInit.cons.sizeOf_spec] at hg; omega
          have h2 : sizeOf gs ≤ sz := by simp only [GlobalInit.cons.sizeOf_spec] at hg; omega
          rw [ih (sizeOf g0) h1 elemTy g0 (Nat.le_refl _), ihn gs h2]
        | zero | nil | expr _ | unionField _ _ => simp [Eval.evalArrayInit]
    have hStr : ∀ (fs : List FieldLayout) (g : GlobalInit) (acc : List MemByte), sizeOf g ≤ sz →
        Eval.evalStructInit prog globs { m with stackDepth := d } fs g acc =
        Eval.evalStructInit prog globs m fs g acc := by
      intro fs
      induction fs with
      | nil => intro _ _ _; simp [Eval.evalStructInit]
      | cons fl rest ihr =>
        intro g acc hg
        cases g with
        | cons g0 gs =>
          have h1 : sizeOf g0 < sz := by simp only [GlobalInit.cons.sizeOf_spec] at hg; omega
          have h2 : sizeOf gs ≤ sz := by simp only [GlobalInit.cons.sizeOf_spec] at hg; omega
          cases g0 with
          | zero =>
            simp only [Eval.evalStructInit]
            exact ihr gs acc h2
          | expr e =>
            simp only [Eval.evalStructInit]
            cases fl.bitOffset? with
            | some _ =>
              simp only [bind, Option.bind, evalExpr_stackDepth]
              cases Eval.evalExpr prog {} {} globs m e with
              | none => rfl
              | some v =>
                dsimp only
                cases Eval.evalCast fl.ty v with
                | none => rfl
                | some v' =>
                  dsimp only
                  cases v' with
                  | bool _ | int _ _ => exact ihr gs _ h2
                  | void | flt _ | ptr _ _ _ | null | fnPtr _ _ | undef | agg _ => rfl
            | none =>
              simp only [bind, Option.bind]
              rw [ih (sizeOf (GlobalInit.expr e)) h1 fl.ty (.expr e) (Nat.le_refl _)]
              cases Eval.evalGlobalInit prog globs m fl.ty (.expr e) with
              | none => rfl
              | some _ => exact ihr gs _ h2
          | nil | cons _ _ | unionField _ _ =>
            simp only [Eval.evalStructInit]
            cases fl.bitOffset? with
            | some _ => rfl
            | none =>
              simp only [bind, Option.bind]
              rw [ih (sizeOf _) h1 fl.ty _ (Nat.le_refl _)]
              cases Eval.evalGlobalInit prog globs m fl.ty _ with
              | none => rfl
              | some _ => exact ihr gs _ h2
        | zero | nil | expr _ | unionField _ _ => simp [Eval.evalStructInit]
    intro ty gi hsz
    cases gi with
    | zero => simp [Eval.evalGlobalInit]
    | nil => simp [Eval.evalGlobalInit]
    | expr e =>
      cases e with
      | strLit bs => simp only [Eval.evalGlobalInit]; cases ty.unqual <;> simp [evalExpr_stackDepth]
      | intLit _ _ | fltLit _ _ | nullPtr _ | var _ _ | addrOfLocal _ _ | addrOfGlobal _ _
      | addrOfFn _ _ _ _ | unary _ _ _ | binary _ _ _ _ | ptrAdd _ _ _ | ptrDiff _ _ _
      | fieldAddr _ _ _ | cast _ _ | vaArg _ _ =>
        simp [Eval.evalGlobalInit, evalExpr_stackDepth]
    | unionField fname g =>
      simp only [Eval.evalGlobalInit]
      cases ty.unqual <;> try rfl
      rename_i tag
      simp only [bind, Option.bind]
      cases lookupRecord? prog.tags tag with
      | none => rfl
      | some r =>
        dsimp only
        cases r.fields.find? (·.name == fname) with
        | none => rfl
        | some fl =>
          dsimp only
          have h1 : sizeOf g < sz := by simp only [GlobalInit.unionField.sizeOf_spec] at hsz; omega
          rw [ih (sizeOf g) h1 fl.ty g (Nat.le_refl _)]
    | cons h t =>
      simp only [Eval.evalGlobalInit]
      cases ty.unqual with
      | array elemTy n => dsimp only; rw [hArr elemTy n (.cons h t) hsz]
      | structTy tag =>
        simp only [bind, Option.bind]
        cases lookupRecord? prog.tags tag with
        | none => rfl
        | some r => exact hStr r.fields (.cons h t) _ hsz
      | unionTy tag =>
        simp only [bind, Option.bind]
        cases lookupRecord? prog.tags tag with
        | none => rfl
        | some r =>
          dsimp only
          cases r.fields with
          | nil => rfl
          | cons fl _ =>
            dsimp only
            have h1 : sizeOf h < sz := by simp only [GlobalInit.cons.sizeOf_spec] at hsz; omega
            rw [ih (sizeOf h) h1 fl.ty h (Nat.le_refl _)]
      | void | bool | int _ | flt _ | ptr _ | fnPtr _ _ _ | const_ _ =>
        have h1 : sizeOf h < sz := by simp only [GlobalInit.cons.sizeOf_spec] at hsz; omega
        exact ih (sizeOf h) h1 ty h (Nat.le_refl _)

private theorem evalGlobalInit_stackDepth {prog : Program} {globs : GlobalAddrEnv} {m : Mem} {d : Nat}
    (ty : CTy) (gi : GlobalInit) :
    Eval.evalGlobalInit prog globs { m with stackDepth := d } ty gi =
    Eval.evalGlobalInit prog globs m ty gi :=
  evalGlobalInit_stackDepth_aux (sizeOf gi) ty gi (Nat.le_refl _)

private theorem globalInitOk_stackDepth {prog : Program} {globs : GlobalAddrEnv} {m : Mem} {d : Nat}
    (h : Eval.GlobalInitOk prog globs m) : Eval.GlobalInitOk prog globs { m with stackDepth := d } := by
  rcases h with ⟨bs, hlen, hnd, hobj⟩
  refine ⟨bs, hlen, hnd, fun i hi => ?_⟩
  rcases hobj i hi with ⟨h1, blk, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨h1, blk, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  by_cases hstd : decide (prog.globals.length ≤ i) = true
  · simp only [hstd, ↓reduceIte] at h9 ⊢; exact h9
  · simp only [hstd, Bool.false_eq_true, ↓reduceIte] at h9 ⊢
    cases hgi : (Core.allInitGlobals prog)[i].init? with
    | some gi =>
      simp only [hgi] at h9 ⊢
      rcases h9 with ⟨raw, hev, hle, hbytes⟩
      exact ⟨raw, by rw [evalGlobalInit_stackDepth]; exact hev, hle, hbytes⟩
    | none =>
      simp only [hgi] at h9 ⊢
      cases hib : (Core.allInitGlobals prog)[i].initBytes? <;> simp only [hib] at h9 ⊢ <;> exact h9

/-- Concrete instantiation of the opaque `CProgramLogic` barrier backed by `StmtRel`, the relational view of `Semantics.step`
and `Heaplet` PCM. Upper proofs never see this definition directly. -/
def c99Logic (ext : ExtHandler) : CProgramLogic where
  Heap := Heaplet
  sepAlg := inferInstance
  PointsTo := c99PointsTo
  ValidPtr := c99ValidPtr
  GlobalPointsTo := c99GlobalPointsTo
  pointsTo_weaken_none := fun _ _ _ _ _ _ ⟨hoff, hsz, bm, bs, hlen, hhi, hal, hrw, _, heq⟩ =>
    ⟨hoff, hsz, bm, bs, hlen, hhi, hal, hrw, trivial, heq⟩
  pointsTo_weaken_const := fun _ _ _ _ _ _ ⟨hoff, hsz, bm, bs, hlen, hhi, hal, _, hdec, heq⟩ =>
    ⟨hoff, hsz, bm, bs, hlen, hhi, hal, fun h => by simp [CTy.isConst] at h, hdec, heq⟩
  globalPointsTo_weaken_none := fun _ _ _ _ _ ⟨hsz, b, bm, bs, hlen, hhi, hal, hrw, _, heq⟩ =>
    ⟨hsz, b, bm, bs, hlen, hhi, hal, hrw, trivial, heq⟩
  validPtr_dup := c99ValidPtr_dup
  AllocToken := fun b dom h => h = { Heaplet.empty with tokens := fun x => if x == b then some dom else none }
  BlockOwned := c99BlockOwned
  SharedBlock := c99SharedBlock
  ByteSlice := c99ByteSlice
  LivePtr := c99LivePtr
  WritableBlock := c99WritableBlock
  ReadableBlock := c99ReadableBlock
  byteSlice_nil_intro := c99ByteSlice_nil_intro
  byteSlice_nil_elim := c99ByteSlice_nil_elim
  byteSlice_split := c99ByteSlice_split
  byteSlice_merge := c99ByteSlice_merge
  byteSlice_weaken := c99ByteSlice_weaken
  sharedBlock_dup := c99SharedBlock_dup
  sharedBlock_weaken_ro := c99SharedBlock_weaken_ro
  validPtr_livePtr := c99ValidPtr_livePtr
  blockOwned_writable := c99BlockOwned_writable
  sharedBlock_writable := c99SharedBlock_writable
  sharedBlock_readable := c99SharedBlock_readable
  writable_readable := c99Writable_readable
  readable_livePtr := c99Readable_livePtr
  livePtr_mono_left := c99LivePtr_mono_left
  livePtr_mono_right := c99LivePtr_mono_right
  writable_mono_left := c99Writable_mono_left
  writable_mono_right := c99Writable_mono_right
  readable_mono_left := c99Readable_mono_left
  readable_mono_right := c99Readable_mono_right
  StackFuel := fun k h => h = Heaplet.ofStackFuel k
  IsRoCStr := c99IsRoCStr
  isRoCStr_cast_ptr := by
    intro v bs h ty hro
    rcases hro with ⟨b, rfl, _⟩
    rfl
  InitialGlobals := c99InitialGlobals
  initialGlobals_split := c99InitialGlobals_split
  globalPointsTo_ptr_cast := c99GlobalPointsTo_ptr_cast
  SpecPred := c99SpecPred
  wp := c99WP ext
  FnValid := c99FnValid ext
  ExtValid := c99ExtValid ext
  ExtValidExit := c99ExtValidExit ext
  ContractHolds := fun prog c budget => ∀ globals, ContractCallSafeRel prog ext globals c budget
  specPred_pure_elim := fun args ret? p h hp => c99SpecPred_pure_elim p h hp
  specPred_pure_intro := by
    intro args ret? p hkind hpure h _
    rcases hkind with rfl | ⟨a, b, rfl | rfl | rfl | rfl | rfl⟩
    · trivial
    all_goals exact hpure
  specPred_and_intro := fun _ _ _ _ _ hp hq h hP => ⟨hp h hP, hq h hP⟩
  stackFuel_split := by
    intro a b h heq
    subst heq
    exact ⟨Heaplet.ofStackFuel a, Heaplet.ofStackFuel b,
      Heaplet.compat_ofStackFuel a b, Heaplet.stackFuel_split_eq a b, rfl, rfl⟩
  stackFuel_merge := by
    intro a b h ⟨h1, h2, _, heq, h1eq, h2eq⟩
    dsimp only at h1eq h2eq
    subst h1eq h2eq
    change h = Heaplet.op (Heaplet.ofStackFuel a) (Heaplet.ofStackFuel b) at heq
    rw [heq, ← Heaplet.stackFuel_split_eq]
  wp_skip := by
    intro prog fn Q R env h hQ n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm _
    exact hnorm n fr env h m os (Nat.le_refl n) hfn hret hlt rfl rfl rfl rfl (Nat.le_refl _)
      hdep hstat hag haddr hQ hcf hholds
  wp_label := by
    intro prog fn lbl body Q R env h hbody n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
    refine safeRetN_step ⟨_, StmtRel.label⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | label =>
      exact hbody k F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds
        (fun j fr' env' h' m' os' hj => hnorm j fr' env' h' m' os' (by omega))
        (fun j rv av h' m' os' hj => hretC j rv av h' m' os' (by omega))
  wp_seq := by
    intro prog fn s1 s2 Q R env h h1 n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
    refine safeRetN_step ⟨_, StmtRel.seq⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | seq =>
      apply h1 k F Phi { fr with rest := .stmt s2 :: fr.rest } rest globals m os
        hfn hret hlt hstk hdep hstat hag haddr hcf hholds
      · intro k' fr' env' h' m' os' hk' hfn' hret' hlt' hstk' haddrEq' hrdst' hrest' hnb' hdep' hstat' hag' haddr' hwp2 hcf' hholds'
        refine safeRetN_step ⟨_, StmtRel.skip_stmt hrest'⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
        intro k'' hk'' s'' hstep2
        cases hstep2 with
        | skip_stmt hfr =>
          rw [hrest'] at hfr; cases hfr
          have hstk2' : ∀ x ∈ fr'.stackBlks, x < m'.nextBlock := fun x hx =>
            Nat.lt_of_lt_of_le (hstk x (hstk' ▸ hx)) hnb'
          apply hwp2 k'' F Phi { fr' with rest := fr.rest } rest globals m' os'
            hfn' hret' hlt' hstk2' hdep' hstat' hag' haddr' hcf' hholds'
          · intro j fr2 env2 h2 m2 os2 hj hfn2 hret2 hlt2 hstk2 haddrEq2 hrdst2 hrest2 hnb2 hdep2 hstat2 hag2 haddr2 hQ2 hcf2 hholds2
            exact hnorm j fr2 env2 h2 m2 os2 (by omega) hfn2 hret2 hlt2 (hstk2.trans hstk') (haddrEq2.trans haddrEq')
              (hrdst2.trans hrdst') hrest2 (Nat.le_trans hnb' hnb2) hdep2 hstat2 hag2 haddr2 hQ2 hcf2 hholds2
          · intro j rv av h2 m2 os2 hj hnb2 hdep2 hstat2 hto hR2 hcf2 hholds2
            have hrc := hretC j rv av h2 m2 os2 (by omega) (Nat.le_trans hnb' hnb2) hdep2 hstat2 hto hR2 hcf2 hholds2
            simpa [hrdst', hstk'] using hrc
        | skip_loop hfr => rw [hrest'] at hfr; cases hfr
        | skip_switchBreak hfr => rw [hrest'] at hfr; cases hfr
        | skip_exitScope hfr => rw [hrest'] at hfr; cases hfr
        | skip_return_top hfr => rw [hrest'] at hfr; cases hfr
        | skip_return_nested hfr => rw [hrest'] at hfr; cases hfr
        | skip_cb hfr => rw [hrest'] at hfr; cases hfr
        | skip_ub hfr => rw [hrest'] at hfr; cases hfr
      · intro k' rv av h' m' os' hk' hnb' hdep' hstat' hto hR' hcf' hholds'
        exact hretC k' rv av h' m' os' (by omega) hnb' hdep' hstat' hto hR' hcf' hholds'
  wp_conseq := by
    intro prog fn s Q1 Q2 R1 R2 env hQ hR h hwp1 n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
    apply hwp1 n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds
    · intro k fr' env' h' m' os' hk hfn' hret' hlt' hstk' haddrEq' hrdst' hrest' hnb' hdep' hstat' hag' haddr' hq1 hcf' hholds'
      exact hnorm k fr' env' h' m' os' hk hfn' hret' hlt' hstk' haddrEq' hrdst' hrest' hnb' hdep' hstat' hag' haddr' (hQ env' h' hq1) hcf' hholds'
    · intro k rv av h' m' os' hk hnb' hdep' hstat' hto hr1 hcf' hholds'
      exact hretC k rv av h' m' os' hk hnb' hdep' hstat' hto (hR av h' hr1) hcf' hholds'
  wp_frame := by
    intro prog fn s Q R FrameP env h ⟨h1, h2, hc12, heq, hwp1, hF2⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
    subst heq
    have ⟨hc2F, hc1_2F⟩ := Heaplet.compat_assoc h1 h2 F hc12 hcf
    have hholds' : Heaplet.Holds globals m (Heaplet.op h1 (Heaplet.op h2 F)) := by
      rwa [← Heaplet.op_assoc h1 h2 F hc12 hcf]
    apply hwp1 n (Heaplet.op h2 F) Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hc1_2F hholds'
    · intro k fr' env' h1' m' os' hk hfn' hret' hlt' hstk' haddrEq' hrdst' hrest' hnb' hdep' hstat' hag' haddr' hq' hc1'_2F hholds1'
      have hcF2 := Heaplet.compat_symm _ _ hc2F
      have hF2_1' : Heaplet.compat (Heaplet.op F h2) h1' := by
        have hsym := Heaplet.compat_symm _ _ hc1'_2F
        rwa [Heaplet.op_comm F h2 hcF2]
      have ⟨h21', hF_21'⟩ := Heaplet.compat_assoc F h2 h1' hcF2 hF2_1'
      have hc1'2 : Heaplet.compat h1' h2 := Heaplet.compat_symm _ _ h21'
      have hc1'2_F : Heaplet.compat (Heaplet.op h1' h2) F := by
        have := Heaplet.compat_symm _ _ hF_21'
        rwa [Heaplet.op_comm h2 h1' h21'] at this
      have hholds2' : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op h1' h2) F) := by
        rwa [Heaplet.op_assoc h1' h2 F hc1'2 hc1'2_F]
      exact hnorm k fr' env' (Heaplet.op h1' h2) m' os' hk hfn' hret' hlt' hstk' haddrEq' hrdst' hrest' hnb' hdep' hstat' hag' haddr'
        ⟨h1', h2, hc1'2, rfl, hq', hF2⟩ hc1'2_F hholds2'
    · intro k rv av h1' m' os' hk hnb' hdep' hstat' hto hr' hc1'_2F hholds1'
      have hcF2 := Heaplet.compat_symm _ _ hc2F
      have hF2_1' : Heaplet.compat (Heaplet.op F h2) h1' := by
        have hsym := Heaplet.compat_symm _ _ hc1'_2F
        rwa [Heaplet.op_comm F h2 hcF2]
      have ⟨h21', hF_21'⟩ := Heaplet.compat_assoc F h2 h1' hcF2 hF2_1'
      have hc1'2 : Heaplet.compat h1' h2 := Heaplet.compat_symm _ _ h21'
      have hc1'2_F : Heaplet.compat (Heaplet.op h1' h2) F := by
        have := Heaplet.compat_symm _ _ hF_21'
        rwa [Heaplet.op_comm h2 h1' h21'] at this
      have hholds2' : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op h1' h2) F) := by
        rwa [Heaplet.op_assoc h1' h2 F hc1'2 hc1'2_F]
      exact hretC k rv av (Heaplet.op h1' h2) m' os' hk hnb' hdep' hstat' hto
        ⟨h1', h2, hc1'2, rfl, hr', hF2⟩ hc1'2_F hholds2'
  wp_setLocal := by
    intro prog fn name rhs v v' Q R env he hc h hQ n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm _
    obtain ⟨sv, hse, hto⟩ := pureEval_sound (prog := prog) (addrLocals := fr.addrLocals)
      (globals := globals) (m := m) hag he
    obtain ⟨sv', hsc, hto'⟩ := castLocal_sound (locals := fr.locals) hlt hto hc
    have hnotva : ∀ a t, rhs ≠ .vaArg a t := fun a t h => by subst h; cases he
    refine safeRetN_step ⟨_, StmtRel.setLocal_ok hnotva hse hsc⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | setLocal_vaArg => exact False.elim (hnotva _ _ rfl)
    | setLocal_ok _ hse2 hsc2 =>
      rw [hse] at hse2; cases hse2
      rw [hsc] at hsc2; cases hsc2
      exact hnorm k { fr with locals := fr.locals.insert name sv' } (env.update name v') h m os
        (Nat.le_of_lt hk) hfn hret hlt rfl rfl rfl rfl (Nat.le_refl _) hdep hstat
        (envAgree_update hag hto') (addrEnvAgree_update haddr) hQ hcf hholds
    | setLocal_ub _ hbad =>
      rw [hse] at hbad
      simp [Option.bind, hsc] at hbad
  wp_if := by
    intro prog fn cond t e v b Q R env he ht h hbr n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
    obtain ⟨sv, hse, hto⟩ := pureEval_sound (prog := prog) (addrLocals := fr.addrLocals)
      (globals := globals) (m := m) hag he
    have hst := isTruthy_sound hto ht
    have hprogIf : ∃ s', StmtRel prog ext (.running (.ifElse cond t e) (fr :: rest) globals m os) s' := by
      cases b
      · exact ⟨_, StmtRel.if_false hse hst⟩
      · exact ⟨_, StmtRel.if_true hse hst⟩
    refine safeRetN_step hprogIf Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | if_true hse2 hst2 =>
      rw [hse] at hse2; cases hse2
      rw [hst] at hst2; cases hst2
      simp only [↓reduceIte] at hbr
      exact hbr k F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds
        (fun j fr' e' h' m' os' hj => hnorm j fr' e' h' m' os' (by omega))
        (fun j rv av h' m' os' hj => hretC j rv av h' m' os' (by omega))
    | if_false hse2 hsf2 =>
      rw [hse] at hse2; cases hse2
      rw [hst] at hsf2; cases hsf2
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      exact hbr k F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds
        (fun j fr' e' h' m' os' hj => hnorm j fr' e' h' m' os' (by omega))
        (fun j rv av h' m' os' hj => hretC j rv av h' m' os' (by omega))
    | if_ub hbad =>
      rw [hse] at hbad; simp [Option.bind, hst] at hbad
  wp_while := by
    intro prog fn cond body Inv Q R env hinv h hI n
    induction n using Nat.strongRecOn generalizing env h with
    | ind n ih =>
      intro F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
      obtain ⟨v, b, he, ht, hbr⟩ := hinv env h hI
      obtain ⟨sv, hse, hto⟩ := pureEval_sound (prog := prog) (addrLocals := fr.addrLocals)
        (globals := globals) (m := m) hag he
      have hst := isTruthy_sound hto ht
      have hprogW : ∃ s', StmtRel prog ext (.running (.whileLoop cond body) (fr :: rest) globals m os) s' := by
        cases b
        · exact ⟨_, StmtRel.while_false hse hst⟩
        · exact ⟨_, StmtRel.while_true hse hst⟩
      refine safeRetN_step hprogW Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
      intro k hk s' hstep
      cases hstep with
      | while_false hse2 hsf2 =>
        rw [hse] at hse2; cases hse2
        rw [hst] at hsf2; cases hsf2
        simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        exact hnorm k fr env h m os (Nat.le_of_lt hk) hfn hret hlt rfl rfl rfl rfl (Nat.le_refl _) hdep hstat hag haddr hbr hcf hholds
      | while_true hse2 hst2 =>
        rw [hse] at hse2; cases hse2
        rw [hst] at hst2; cases hst2
        simp only [↓reduceIte] at hbr
        apply hbr k F Phi { fr with rest := .loop cond body :: fr.rest } rest globals m os
          hfn hret hlt hstk hdep hstat hag haddr hcf hholds
        · intro k' fr' env' h' m' os' hk' hfn' hret' hlt' hstk' haddrEq' hrdst' hrest' hnb' hdep' hstat' hag' haddr' hI' hcf' hholds'
          refine safeRetN_step ⟨_, StmtRel.skip_loop hrest'⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
          intro k'' hk'' s'' hstep2
          cases hstep2 with
          | skip_stmt hfr => rw [hrest'] at hfr; cases hfr
          | skip_switchBreak hfr => rw [hrest'] at hfr; cases hfr
          | skip_exitScope hfr => rw [hrest'] at hfr; cases hfr
          | skip_return_top hfr => rw [hrest'] at hfr; cases hfr
          | skip_return_nested hfr => rw [hrest'] at hfr; cases hfr
          | skip_cb hfr => rw [hrest'] at hfr; cases hfr
          | skip_ub hfr => rw [hrest'] at hfr; cases hfr
          | skip_loop hfr =>
            rw [hrest'] at hfr; cases hfr
            have hstk2' : ∀ x ∈ fr'.stackBlks, x < m'.nextBlock := fun x hx =>
              Nat.lt_of_lt_of_le (hstk x (hstk' ▸ hx)) hnb'
            exact ih k'' (by omega) env' h' hI' F Phi { fr' with rest := fr.rest } rest globals m' os'
              hfn' hret' hlt' hstk2' hdep' hstat' hag' haddr' hcf' hholds'
              (fun j fr2 e2 h2 m2 os2 hj hfn2 hret2 hlt2 hstk2 haddrEq2 hrdst2 hrest2 hnb2 =>
                hnorm j fr2 e2 h2 m2 os2 (by omega) hfn2 hret2 hlt2 (hstk2.trans hstk') (haddrEq2.trans haddrEq')
                  (hrdst2.trans hrdst') hrest2 (Nat.le_trans hnb' hnb2))
              (fun j rv av h2 m2 os2 hj hnb2 hdep2 hstat2 hto2 hR2 hcf2 hholds2 => by
                have hrc := hretC j rv av h2 m2 os2 (by omega) (Nat.le_trans hnb' hnb2) hdep2 hstat2 hto2 hR2 hcf2 hholds2
                simpa [hrdst', hstk'] using hrc)
        · intro k' rv av h' m' os' hk' hnb' hdep' hstat' hto' hR' hcf' hholds'
          exact hretC k' rv av h' m' os' (by omega) hnb' hdep' hstat' hto' hR' hcf' hholds'
      | while_ub hbad =>
        rw [hse] at hbad; simp [Option.bind, hst] at hbad
  wp_while_break := by
    intro prog fn pre exitCond body Inv Q R env hinv h hI n
    induction n using Nat.strongRecOn generalizing env h with
    | ind n ih =>
      intro F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
      let fullBody := Stmt.seq pre (Stmt.seq (Stmt.ifElse exitCond Stmt.breakStmt Stmt.skip) body)
      have h1ev : Eval.evalExpr prog fr.locals fr.addrLocals globals m (.intLit .i32 1) = some (.int .i32 1) := by
        simp [Eval.evalExpr, Eval.ofIntExact, IntKind.signed, IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.bits]
      have h1tr : Eval.isTruthy (.int .i32 1) = some true := by decide
      refine safeRetN_step ⟨_, StmtRel.while_true h1ev h1tr⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
      intro k1 hk1 s1 hstep1
      cases hstep1 with
      | while_false hse hsf => rw [h1ev] at hse; cases hse; rw [h1tr] at hsf; cases hsf
      | while_ub hbad => simp only [Option.bind, h1ev, h1tr] at hbad; cases hbad
      | while_true _ _ =>
        refine safeRetN_step ⟨_, StmtRel.seq⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
        intro k2 hk2 s2 hstep2
        cases hstep2 with
        | seq =>
          have hpreWP := hinv env h hI
          apply hpreWP k2 F Phi
            { fr with rest := .stmt (.seq (.ifElse exitCond .breakStmt .skip) body) :: .loop (.intLit .i32 1) fullBody :: fr.rest }
            rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds
          · intro k3 fr3 env3 h3 m3 os3 hk3 hfn3 hret3 hlt3 hstk3 haddrEq3 hrdst3 hrest3 hnb3 hdep3 hstat3 hag3 haddr3 hcond hcf3 hholds3
            obtain ⟨v, b, he, ht, hbr⟩ := hcond
            obtain ⟨sv, hse, hto⟩ := pureEval_sound (prog := prog) (addrLocals := fr3.addrLocals)
              (globals := globals) (m := m3) hag3 he
            have hst := isTruthy_sound hto ht
            refine safeRetN_step ⟨_, StmtRel.skip_stmt hrest3⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
            intro k4 hk4 s4 hstep4
            cases hstep4 with
            | skip_loop hfr => rw [hrest3] at hfr; cases hfr
            | skip_switchBreak hfr => rw [hrest3] at hfr; cases hfr
            | skip_exitScope hfr => rw [hrest3] at hfr; cases hfr
            | skip_return_top hfr => rw [hrest3] at hfr; cases hfr
            | skip_return_nested hfr => rw [hrest3] at hfr; cases hfr
            | skip_cb hfr => rw [hrest3] at hfr; cases hfr
            | skip_ub hfr => rw [hrest3] at hfr; cases hfr
            | skip_stmt hfr =>
              rw [hrest3] at hfr; cases hfr
              refine safeRetN_step ⟨_, StmtRel.seq⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
              intro k5 hk5 s5 hstep5
              cases hstep5 with
              | seq =>
                have hprogEx : ∃ s', StmtRel prog ext (.running (.ifElse exitCond .breakStmt .skip)
                    ({ fr3 with rest := .stmt body :: .loop (.intLit .i32 1) fullBody :: fr.rest } :: rest) globals m3 os3) s' := by
                  cases b
                  · exact ⟨_, StmtRel.if_false hse hst⟩
                  · exact ⟨_, StmtRel.if_true hse hst⟩
                refine safeRetN_step hprogEx Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
                intro k6 hk6 s6 hstep6
                cases hstep6 with
                | if_ub hbad => rw [hse] at hbad; simp [Option.bind, hst] at hbad
                | if_true hse2 hst2 =>
                  rw [hse] at hse2; cases hse2; rw [hst] at hst2; cases hst2
                  simp only [↓reduceIte] at hbr
                  refine safeRetN_step ⟨_, StmtRel.break_ok (hu := rfl)⟩
                    Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
                  intro k7 hk7 s7 hstep7
                  cases hstep7 with
                  | break_ub hu => simp [Eval.unwindBreak] at hu
                  | break_ok hu =>
                    simp only [Eval.unwindBreak, Option.some.injEq, Prod.mk.injEq] at hu
                    rcases hu with ⟨rfl, rfl, rfl, rfl, rfl⟩
                    have hfreeNil : m3.freeStack [] = m3 := by cases m3; simp [Mem.freeStack, Mem.freeStackArr]
                    rw [hfreeNil]
                    have hstkEq : fr3.stackBlks.filter (fun b => !([].contains b)) = fr.stackBlks := by
                      rw [filter_not_contains_nil, hstk3]
                    exact hnorm k7 _ env3 h3 m3 os3 (by omega) hfn3 hret3 hlt3 hstkEq haddrEq3 hrdst3 rfl hnb3 hdep3 hstat3 hag3 haddr3 hbr hcf3 hholds3
                | if_false hse2 hsf2 =>
                  rw [hse] at hse2; cases hse2; rw [hst] at hsf2; cases hsf2
                  simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                  refine safeRetN_step ⟨_, StmtRel.skip_stmt rfl⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
                  intro k7 hk7 s7 hstep7
                  cases hstep7 with
                  | skip_loop hfr => cases hfr
                  | skip_switchBreak hfr => cases hfr
                  | skip_exitScope hfr => cases hfr
                  | skip_return_top hfr => cases hfr
                  | skip_return_nested hfr => cases hfr
                  | skip_cb hfr => cases hfr
                  | skip_ub hfr => cases hfr
                  | skip_stmt hfr =>
                    cases hfr
                    have hstk3' : ∀ x ∈ fr3.stackBlks, x < m3.nextBlock := fun x hx =>
                      Nat.lt_of_lt_of_le (hstk x (hstk3 ▸ hx)) hnb3
                    apply hbr k7 F Phi { fr3 with rest := .loop (.intLit .i32 1) fullBody :: fr.rest } rest globals m3 os3
                      hfn3 hret3 hlt3 hstk3' hdep3 hstat3 hag3 haddr3 hcf3 hholds3
                    · intro k8 fr8 env8 h8 m8 os8 hk8 hfn8 hret8 hlt8 hstk8 haddrEq8 hrdst8 hrest8 hnb8 hdep8 hstat8 hag8 haddr8 hI8 hcf8 hholds8
                      refine safeRetN_step ⟨_, StmtRel.skip_loop hrest8⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
                      intro k9 hk9 s9 hstep9
                      cases hstep9 with
                      | skip_stmt hfr => rw [hrest8] at hfr; cases hfr
                      | skip_switchBreak hfr => rw [hrest8] at hfr; cases hfr
                      | skip_exitScope hfr => rw [hrest8] at hfr; cases hfr
                      | skip_return_top hfr => rw [hrest8] at hfr; cases hfr
                      | skip_return_nested hfr => rw [hrest8] at hfr; cases hfr
                      | skip_cb hfr => rw [hrest8] at hfr; cases hfr
                      | skip_ub hfr => rw [hrest8] at hfr; cases hfr
                      | skip_loop hfr =>
                        rw [hrest8] at hfr; cases hfr
                        have hstk8' : ∀ x ∈ fr8.stackBlks, x < m8.nextBlock := fun x hx =>
                          Nat.lt_of_lt_of_le (hstk3' x (hstk8 ▸ hx)) hnb8
                        exact ih k9 (by omega) env8 h8 hI8 F Phi { fr8 with rest := fr.rest } rest globals m8 os8
                          hfn8 hret8 hlt8 hstk8' hdep8 hstat8 hag8 haddr8 hcf8 hholds8
                          (fun j fr9 e9 h9 m9 os9 hj hfn9 hret9 hlt9 hstk9 haddrEq9 hrdst9 hrest9 hnb9 =>
                            hnorm j fr9 e9 h9 m9 os9 (by omega) hfn9 hret9 hlt9
                              (hstk9.trans (hstk8.trans hstk3)) (haddrEq9.trans (haddrEq8.trans haddrEq3))
                              (hrdst9.trans (hrdst8.trans hrdst3)) hrest9 (Nat.le_trans hnb3 (Nat.le_trans hnb8 hnb9)))
                          (fun j rv av h9 m9 os9 hj hnb9 hdep9 hstat9 hto9 hR9 hcf9 hholds9 => by
                            have hrc := hretC j rv av h9 m9 os9 (by omega) (Nat.le_trans hnb3 (Nat.le_trans hnb8 hnb9)) hdep9 hstat9 hto9 hR9 hcf9 hholds9
                            simpa [hrdst8, hrdst3, hstk8, hstk3] using hrc)
                    · intro k8 rv av h8 m8 os8 hk8 hnb8 hdep8 hstat8 hto8 hR8 hcf8 hholds8
                      have hrc := hretC k8 rv av h8 m8 os8 (by omega) (Nat.le_trans hnb3 hnb8) hdep8 hstat8 hto8 hR8 hcf8 hholds8
                      simpa [hrdst3, hstk3] using hrc
          · intro k3 rv av h3 m3 os3 hk3 hnb3 hdep3 hstat3 hto3 hR3 hcf3 hholds3
            exact hretC k3 rv av h3 m3 os3 (by omega) hnb3 hdep3 hstat3 hto3 hR3 hcf3 hholds3
  wp_while_if_break := by
    intro prog fn exitCond body Inv Q R env hinv h hI n
    induction n using Nat.strongRecOn generalizing env h with
    | ind n ih =>
      intro F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
      let fullBody := Stmt.ifElse exitCond Stmt.breakStmt body
      have h1ev : Eval.evalExpr prog fr.locals fr.addrLocals globals m (.intLit .i32 1) = some (.int .i32 1) := by
        simp [Eval.evalExpr, Eval.ofIntExact, IntKind.signed, IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.bits]
      have h1tr : Eval.isTruthy (.int .i32 1) = some true := by decide
      refine safeRetN_step ⟨_, StmtRel.while_true h1ev h1tr⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
      intro k1 hk1 s1 hstep1
      cases hstep1 with
      | while_false hse hsf => rw [h1ev] at hse; cases hse; rw [h1tr] at hsf; cases hsf
      | while_ub hbad => simp only [Option.bind, h1ev, h1tr] at hbad; cases hbad
      | while_true _ _ =>
        obtain ⟨v, b, he, ht, hbr⟩ := hinv env h hI
        obtain ⟨sv, hse, hto⟩ := pureEval_sound (prog := prog) (addrLocals := fr.addrLocals)
          (globals := globals) (m := m) hag he
        have hst := isTruthy_sound hto ht
        have hprogEx : ∃ s', StmtRel prog ext (.running fullBody
            ({ fr with rest := .loop (.intLit .i32 1) fullBody :: fr.rest } :: rest) globals m os) s' := by
          cases b
          · exact ⟨_, StmtRel.if_false hse hst⟩
          · exact ⟨_, StmtRel.if_true hse hst⟩
        refine safeRetN_step hprogEx Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
        intro k2 hk2 s2 hstep2
        cases hstep2 with
        | if_ub hbad => rw [hse] at hbad; simp [Option.bind, hst] at hbad
        | if_true hse2 hst2 =>
          rw [hse] at hse2; cases hse2; rw [hst] at hst2; cases hst2
          simp only [↓reduceIte] at hbr
          refine safeRetN_step ⟨_, StmtRel.break_ok (hu := rfl)⟩
            Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
          intro k3 hk3 s3 hstep3
          cases hstep3 with
          | break_ub hu => simp [Eval.unwindBreak] at hu
          | break_ok hu =>
            simp only [Eval.unwindBreak, Option.some.injEq, Prod.mk.injEq] at hu
            rcases hu with ⟨rfl, rfl, rfl, rfl, rfl⟩
            have hfreeNil : m.freeStack [] = m := by cases m; simp [Mem.freeStack, Mem.freeStackArr]
            rw [hfreeNil]
            exact hnorm k3 _ env h m os (by omega) hfn hret hlt (filter_not_contains_nil fr.stackBlks) rfl rfl rfl (Nat.le_refl _) hdep hstat hag haddr hbr hcf hholds
        | if_false hse2 hsf2 =>
          rw [hse] at hse2; cases hse2; rw [hst] at hsf2; cases hsf2
          simp only [Bool.false_eq_true, ↓reduceIte] at hbr
          apply hbr k2 F Phi { fr with rest := .loop (.intLit .i32 1) fullBody :: fr.rest } rest globals m os
            hfn hret hlt hstk hdep hstat hag haddr hcf hholds
          · intro k3 fr3 env3 h3 m3 os3 hk3 hfn3 hret3 hlt3 hstk3 haddrEq3 hrdst3 hrest3 hnb3 hdep3 hstat3 hag3 haddr3 hI3 hcf3 hholds3
            refine safeRetN_step ⟨_, StmtRel.skip_loop hrest3⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
            intro k4 hk4 s4 hstep4
            cases hstep4 with
            | skip_stmt hfr => rw [hrest3] at hfr; cases hfr
            | skip_switchBreak hfr => rw [hrest3] at hfr; cases hfr
            | skip_exitScope hfr => rw [hrest3] at hfr; cases hfr
            | skip_return_top hfr => rw [hrest3] at hfr; cases hfr
            | skip_return_nested hfr => rw [hrest3] at hfr; cases hfr
            | skip_cb hfr => rw [hrest3] at hfr; cases hfr
            | skip_ub hfr => rw [hrest3] at hfr; cases hfr
            | skip_loop hfr =>
              rw [hrest3] at hfr; cases hfr
              have hstk3' : ∀ x ∈ fr3.stackBlks, x < m3.nextBlock := fun x hx =>
                Nat.lt_of_lt_of_le (hstk x (hstk3 ▸ hx)) hnb3
              exact ih k4 (by omega) env3 h3 hI3 F Phi { fr3 with rest := fr.rest } rest globals m3 os3
                hfn3 hret3 hlt3 hstk3' hdep3 hstat3 hag3 haddr3 hcf3 hholds3
                (fun j fr4 e4 h4 m4 os4 hj hfn4 hret4 hlt4 hstk4 haddrEq4 hrdst4 hrest4 hnb4 =>
                  hnorm j fr4 e4 h4 m4 os4 (by omega) hfn4 hret4 hlt4
                    (hstk4.trans hstk3) (haddrEq4.trans haddrEq3) (hrdst4.trans hrdst3) hrest4 (Nat.le_trans hnb3 hnb4))
                (fun j rv av h4 m4 os4 hj hnb4 hdep4 hstat4 hto4 hR4 hcf4 hholds4 => by
                  have hrc := hretC j rv av h4 m4 os4 (by omega) (Nat.le_trans hnb3 hnb4) hdep4 hstat4 hto4 hR4 hcf4 hholds4
                  simpa [hrdst3, hstk3] using hrc)
          · intro k3 rv av h3 m3 os3 hk3 hnb3 hdep3 hstat3 hto3 hR3 hcf3 hholds3
            exact hretC k3 rv av h3 m3 os3 (by omega) hnb3 hdep3 hstat3 hto3 hR3 hcf3 hholds3
  wp_while_post_break := by
    intro prog fn body exitCond Inv Q R env hinv h hI n
    induction n using Nat.strongRecOn generalizing env h with
    | ind n ih =>
      intro F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
      let fullBody := Stmt.seq body (Stmt.ifElse exitCond Stmt.breakStmt Stmt.skip)
      have h1ev : Eval.evalExpr prog fr.locals fr.addrLocals globals m (.intLit .i32 1) = some (.int .i32 1) := by
        simp [Eval.evalExpr, Eval.ofIntExact, IntKind.signed, IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.bits]
      have h1tr : Eval.isTruthy (.int .i32 1) = some true := by decide
      refine safeRetN_step ⟨_, StmtRel.while_true h1ev h1tr⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
      intro k1 hk1 s1 hstep1
      cases hstep1 with
      | while_false hse hsf => rw [h1ev] at hse; cases hse; rw [h1tr] at hsf; cases hsf
      | while_ub hbad => simp only [Option.bind, h1ev, h1tr] at hbad; cases hbad
      | while_true _ _ =>
        refine safeRetN_step ⟨_, StmtRel.seq⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
        intro k2 hk2 s2 hstep2
        cases hstep2 with
        | seq =>
          apply (hinv env h hI) k2 F Phi
            { fr with rest := .stmt (.ifElse exitCond .breakStmt .skip) :: .loop (.intLit .i32 1) fullBody :: fr.rest }
            rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds
          · intro k3 fr3 env3 h3 m3 os3 hk3 hfn3 hret3 hlt3 hstk3 haddrEq3 hrdst3 hrest3 hnb3 hdep3 hstat3 hag3 haddr3 hcond hcf3 hholds3
            obtain ⟨v, b, he, ht, hbr⟩ := hcond
            obtain ⟨sv, hse, hto⟩ := pureEval_sound (prog := prog) (addrLocals := fr3.addrLocals)
              (globals := globals) (m := m3) hag3 he
            have hst := isTruthy_sound hto ht
            refine safeRetN_step ⟨_, StmtRel.skip_stmt hrest3⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
            intro k4 hk4 s4 hstep4
            cases hstep4 with
            | skip_loop hfr => rw [hrest3] at hfr; cases hfr
            | skip_switchBreak hfr => rw [hrest3] at hfr; cases hfr
            | skip_exitScope hfr => rw [hrest3] at hfr; cases hfr
            | skip_return_top hfr => rw [hrest3] at hfr; cases hfr
            | skip_return_nested hfr => rw [hrest3] at hfr; cases hfr
            | skip_cb hfr => rw [hrest3] at hfr; cases hfr
            | skip_ub hfr => rw [hrest3] at hfr; cases hfr
            | skip_stmt hfr =>
              rw [hrest3] at hfr; cases hfr
              have hprogEx : ∃ s', StmtRel prog ext (.running (.ifElse exitCond .breakStmt .skip)
                  ({ fr3 with rest := .loop (.intLit .i32 1) fullBody :: fr.rest } :: rest) globals m3 os3) s' := by
                cases b
                · exact ⟨_, StmtRel.if_false hse hst⟩
                · exact ⟨_, StmtRel.if_true hse hst⟩
              refine safeRetN_step hprogEx Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
              intro k5 hk5 s5 hstep5
              cases hstep5 with
              | if_ub hbad => rw [hse] at hbad; simp [Option.bind, hst] at hbad
              | if_true hse2 hst2 =>
                rw [hse] at hse2; cases hse2; rw [hst] at hst2; cases hst2
                simp only [↓reduceIte] at hbr
                refine safeRetN_step ⟨_, StmtRel.break_ok (hu := rfl)⟩
                  Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
                intro k6 hk6 s6 hstep6
                cases hstep6 with
                | break_ub hu => simp [Eval.unwindBreak] at hu
                | break_ok hu =>
                  simp only [Eval.unwindBreak, Option.some.injEq, Prod.mk.injEq] at hu
                  rcases hu with ⟨rfl, rfl, rfl, rfl, rfl⟩
                  have hfreeNil : m3.freeStack [] = m3 := by cases m3; simp [Mem.freeStack, Mem.freeStackArr]
                  rw [hfreeNil]
                  have hstkEq : fr3.stackBlks.filter (fun b => !([].contains b)) = fr.stackBlks := by
                    rw [filter_not_contains_nil, hstk3]
                  exact hnorm k6 _ env3 h3 m3 os3 (by omega) hfn3 hret3 hlt3 hstkEq haddrEq3 hrdst3 rfl hnb3 hdep3 hstat3 hag3 haddr3 hbr hcf3 hholds3
              | if_false hse2 hsf2 =>
                rw [hse] at hse2; cases hse2; rw [hst] at hsf2; cases hsf2
                simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                refine safeRetN_step ⟨_, StmtRel.skip_loop rfl⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
                intro k6 hk6 s6 hstep6
                cases hstep6 with
                | skip_stmt hfr => cases hfr
                | skip_switchBreak hfr => cases hfr
                | skip_exitScope hfr => cases hfr
                | skip_return_top hfr => cases hfr
                | skip_return_nested hfr => cases hfr
                | skip_cb hfr => cases hfr
                | skip_ub hfr => cases hfr
                | skip_loop hfr =>
                  cases hfr
                  have hstk3' : ∀ x ∈ fr3.stackBlks, x < m3.nextBlock := fun x hx =>
                    Nat.lt_of_lt_of_le (hstk x (hstk3 ▸ hx)) hnb3
                  exact ih k6 (by omega) env3 h3 hbr F Phi { fr3 with rest := fr.rest } rest globals m3 os3
                    hfn3 hret3 hlt3 hstk3' hdep3 hstat3 hag3 haddr3 hcf3 hholds3
                    (fun j fr4 e4 h4 m4 os4 hj hfn4 hret4 hlt4 hstk4 haddrEq4 hrdst4 hrest4 hnb4 =>
                      hnorm j fr4 e4 h4 m4 os4 (by omega) hfn4 hret4 hlt4
                        (hstk4.trans hstk3) (haddrEq4.trans haddrEq3) (hrdst4.trans hrdst3) hrest4 (Nat.le_trans hnb3 hnb4))
                    (fun j rv av h4 m4 os4 hj hnb4 hdep4 hstat4 hto4 hR4 hcf4 hholds4 => by
                      have hrc := hretC j rv av h4 m4 os4 (by omega) (Nat.le_trans hnb3 hnb4) hdep4 hstat4 hto4 hR4 hcf4 hholds4
                      simpa [hrdst3, hstk3] using hrc)
          · intro k3 rv av h3 m3 os3 hk3 hnb3 hdep3 hstat3 hto3 hR3 hcf3 hholds3
            exact hretC k3 rv av h3 m3 os3 (by omega) hnb3 hdep3 hstat3 hto3 hR3 hcf3 hholds3
  wp_intro_strLit := by
    intro prog fn bs s Q R env hbs h hpre n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
    obtain ⟨b, hro⟩ := hstat.1 bs hbs
    obtain ⟨hcRo, hholdsRo⟩ := Heaplet.holds_add_roStr hholds hro
    have hcFh := Heaplet.compat_symm _ _ hcf
    have hFh_ro : Heaplet.compat (Heaplet.op F h) (Heaplet.ofRoStr b bs) := by
      have hsym := Heaplet.compat_symm _ _ hcRo
      rwa [Heaplet.op_comm F h hcFh]
    have ⟨hc_h_ro, hc_F_hro⟩ := Heaplet.compat_assoc F h (Heaplet.ofRoStr b bs) hcFh hFh_ro
    have hc_hro_F : Heaplet.compat (Heaplet.op h (Heaplet.ofRoStr b bs)) F :=
      Heaplet.compat_symm _ _ hc_F_hro
    have hholds' : Heaplet.Holds globals m (Heaplet.op (Heaplet.op h (Heaplet.ofRoStr b bs)) F) := by
      have heqH : Heaplet.op (Heaplet.op h (Heaplet.ofRoStr b bs)) F =
          Heaplet.op (Heaplet.ofRoStr b bs) (Heaplet.op h F) := by
        have h2 := Heaplet.op_comm (Heaplet.ofRoStr b bs) (Heaplet.op h F) hcRo
        rw [h2, Heaplet.op_assoc h F (Heaplet.ofRoStr b bs) hcf (Heaplet.compat_symm _ _ hcRo)]
        rw [Heaplet.op_assoc h (Heaplet.ofRoStr b bs) F hc_h_ro hc_hro_F]
        have hc_ro_F : Heaplet.compat (Heaplet.ofRoStr b bs) F :=
          Heaplet.compat_symm _ _ (Heaplet.compat_assoc h F (Heaplet.ofRoStr b bs) hcf (Heaplet.compat_symm _ _ hcRo)).1
        rw [Heaplet.op_comm (Heaplet.ofRoStr b bs) F hc_ro_F]
      rwa [heqH]
    exact hpre (.ptr b 0 0 (bs.length + 1)) (Heaplet.ofRoStr b bs) hc_h_ro ⟨b, rfl, rfl⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hc_hro_F hholds' hnorm hretC
  wp_setLocal_strLit := by
    intro prog fn name bs Q R env hbs hcast h hpre n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm _
    obtain ⟨b, hro⟩ := hstat.1 bs hbs
    rcases hro with ⟨hpool, blk, hblk, hperm, hdom, hsz, hbytes, hnul⟩
    have hro' : m.hasRoCStr b bs := ⟨hpool, blk, hblk, hperm, hdom, hsz, hbytes, hnul⟩
    have hse : Eval.evalExpr prog fr.locals fr.addrLocals globals m (.strLit bs) =
        some (.ptr b 0 (Mem.fullSubObj blk)) := by
      simp [Eval.evalExpr, hpool, hblk]
    have hto : toAbsVal (.ptr b 0 (Mem.fullSubObj blk)) = some (.ptr b 0 0 (bs.length + 1)) := by
      simp [toAbsVal, Mem.fullSubObj, hsz]
    have hcLoc : castLocal (fnLocalTys fn) name (.ptr b 0 0 (bs.length + 1)) = some (.ptr b 0 0 (bs.length + 1)) :=
      hcast b
    obtain ⟨sv', hsc, hto'⟩ := castLocal_sound (locals := fr.locals) hlt hto hcLoc
    obtain ⟨hcRo, hholdsRo⟩ := Heaplet.holds_add_roStr hholds hro'
    have hcFh := Heaplet.compat_symm _ _ hcf
    have hFh_ro : Heaplet.compat (Heaplet.op F h) (Heaplet.ofRoStr b bs) := by
      have hsym := Heaplet.compat_symm _ _ hcRo
      rwa [Heaplet.op_comm F h hcFh]
    have ⟨hc_h_ro, hc_F_hro⟩ := Heaplet.compat_assoc F h (Heaplet.ofRoStr b bs) hcFh hFh_ro
    have hc_hro_F := Heaplet.compat_symm _ _ hc_F_hro
    have hholds' : Heaplet.Holds globals m (Heaplet.op (Heaplet.op h (Heaplet.ofRoStr b bs)) F) := by
      have heqH : Heaplet.op (Heaplet.op h (Heaplet.ofRoStr b bs)) F =
          Heaplet.op (Heaplet.ofRoStr b bs) (Heaplet.op h F) := by
        have h2 := Heaplet.op_comm (Heaplet.ofRoStr b bs) (Heaplet.op h F) hcRo
        rw [h2, Heaplet.op_assoc h F (Heaplet.ofRoStr b bs) hcf (Heaplet.compat_symm _ _ hcRo)]
        rw [Heaplet.op_assoc h (Heaplet.ofRoStr b bs) F hc_h_ro hc_hro_F]
        have hc_ro_F : Heaplet.compat (Heaplet.ofRoStr b bs) F :=
          Heaplet.compat_symm _ _ (Heaplet.compat_assoc h F (Heaplet.ofRoStr b bs) hcf (Heaplet.compat_symm _ _ hcRo)).1
        rw [Heaplet.op_comm (Heaplet.ofRoStr b bs) F hc_ro_F]
      rwa [heqH]
    have hQ' := hpre (.ptr b 0 0 (bs.length + 1)) (Heaplet.ofRoStr b bs) hc_h_ro ⟨b, rfl, rfl⟩
    refine safeRetN_step ⟨_, StmtRel.setLocal_ok (fun _ _ h => by cases h) hse hsc⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | setLocal_ok _ hse2 hsc2 =>
      rw [hse] at hse2; cases hse2
      rw [hsc] at hsc2; cases hsc2
      exact hnorm k { fr with locals := fr.locals.insert name sv' }
        (env.update name (.ptr b 0 0 (bs.length + 1))) (Heaplet.op h (Heaplet.ofRoStr b bs)) m os
        (Nat.le_of_lt hk) hfn hret hlt rfl rfl rfl rfl (Nat.le_refl _) hdep hstat
        (envAgree_update hag hto') (addrEnvAgree_update haddr) hQ' hc_hro_F hholds'
    | setLocal_ub _ hbad =>
      rw [hse] at hbad; simp [Option.bind, hsc] at hbad
  wp_setLocal_rich := by
    intro prog fn name rhs strs v v' livePtrs exactBlks Q R env he hc h ⟨hlive, hblks, hstrs, hQ⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm _
    obtain ⟨sv, hse, hto⟩ := evalRichExpr_sound hag haddr hholds
      (hasRoCStr_of_strs hholds hstrs) he hlive hblks
    obtain ⟨sv', hsc, hto'⟩ := castLocal_sound (locals := fr.locals) hlt hto hc
    have hnotva : ∀ a t, rhs ≠ .vaArg a t := fun a t h => by subst h; cases hse
    refine safeRetN_step ⟨_, StmtRel.setLocal_ok hnotva hse hsc⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | setLocal_vaArg => exact False.elim (hnotva _ _ rfl)
    | setLocal_ok _ hse2 hsc2 =>
      rw [hse] at hse2; cases hse2
      rw [hsc] at hsc2; cases hsc2
      exact hnorm k { fr with locals := fr.locals.insert name sv' } (env.update name v') h m os
        (Nat.le_of_lt hk) hfn hret hlt rfl rfl rfl rfl (Nat.le_refl _) hdep hstat
        (envAgree_update hag hto') (addrEnvAgree_update haddr) hQ hcf hholds
    | setLocal_ub _ hbad =>
      rw [hse] at hbad; simp [Option.bind, hsc] at hbad
  wp_return_expr := by
    intro prog fn e v rv Q R env he hc h hR n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds _ hretC
    obtain ⟨sv, hse, hto⟩ := pureEval_sound (prog := prog) (addrLocals := fr.addrLocals)
      (globals := globals) (m := m) hag he
    obtain ⟨srv, hsc, htor⟩ := pureCast_sound hto hc
    rw [← hret] at hsc
    have hrc0 := hretC n srv rv h m os (Nat.le_refl n) (Nat.le_refl _) hdep hstat htor hR hcf hholds
    have hprogRet : ∃ s', StmtRel prog ext (.running (.returnStmt (some e)) (fr :: rest) globals m os) s' := by
      cases rest with
      | nil => exact ⟨_, StmtRel.return_top_ok ⟨sv, hse, hsc⟩⟩
      | cons caller rs =>
        cases hd : fr.retDst? with
        | none => exact ⟨_, StmtRel.return_nested_ok (locals' := caller.locals) hfn.2 ⟨sv, hse, hsc⟩ (by simp [hd])⟩
        | some d =>
          simp only [hd] at hrc0
          obtain ⟨⟨loc', hloc'⟩, _⟩ := hrc0
          exact ⟨_, StmtRel.return_nested_ok (locals' := loc') hfn.2 ⟨sv, hse, hsc⟩ (by simp [hd, hloc'])⟩
    refine safeRetN_step hprogRet Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | return_top_ok hretEv =>
      obtain ⟨sv2, hse2, hsc2⟩ := hretEv
      rw [hse] at hse2; cases hse2
      rw [hsc] at hsc2; cases hsc2
      exact safeRetN_returned (hretC k srv rv h m os (Nat.le_of_lt hk) (Nat.le_refl _) hdep hstat htor hR hcf hholds)
    | return_cb hcb => rw [hfn.2] at hcb; cases hcb
    | return_nested_ok _ hretEv hbind =>
      obtain ⟨sv2, hse2, hsc2⟩ := hretEv
      rw [hse] at hse2; cases hse2
      rw [hsc] at hsc2; cases hsc2
      have hrc := hretC k srv rv h m os (Nat.le_of_lt hk) (Nat.le_refl _) hdep hstat htor hR hcf hholds
      cases hd : fr.retDst? with
      | none =>
        rw [hd] at hbind hrc
        subst hbind
        exact hrc
      | some d =>
        rw [hd] at hbind hrc
        exact hrc.2 _ hbind
    | return_ub hbad =>
      exfalso
      apply hbad
      refine ⟨srv, ⟨sv, hse, hsc⟩, ?_⟩
      cases rest with
      | nil => trivial
      | cons caller rs =>
        rw [hfn.2]
        cases hd : fr.retDst? with
        | none => trivial
        | some d =>
          simp only [hd] at hrc0
          obtain ⟨⟨loc', hloc'⟩, _⟩ := hrc0
          simp [hloc']
  wp_return_void := by
    intro prog fn Q R env hvoid h hR n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds _ hretC
    have hfrVoid : fr.retTy.isVoid = true := by rw [hret]; exact hvoid
    have hrc0 := hretC n .void .void h m os (Nat.le_refl n) (Nat.le_refl _) hdep hstat rfl hR hcf hholds
    have hprogRet : ∃ s', StmtRel prog ext (.running (.returnStmt none) (fr :: rest) globals m os) s' := by
      cases rest with
      | nil => exact ⟨_, StmtRel.return_top_ok ⟨hfrVoid, rfl⟩⟩
      | cons caller rs =>
        cases hd : fr.retDst? with
        | none => exact ⟨_, StmtRel.return_nested_ok (locals' := caller.locals) hfn.2 ⟨hfrVoid, rfl⟩ (by simp [hd])⟩
        | some d =>
          simp only [hd] at hrc0
          obtain ⟨⟨loc', hloc'⟩, _⟩ := hrc0
          exact ⟨_, StmtRel.return_nested_ok (locals' := loc') hfn.2 ⟨hfrVoid, rfl⟩ (by simp [hd, hloc'])⟩
    refine safeRetN_step hprogRet Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | return_top_ok hretEv =>
      rcases hretEv with ⟨_, rfl⟩
      exact safeRetN_returned (hretC k .void .void h m os (Nat.le_of_lt hk) (Nat.le_refl _) hdep hstat rfl hR hcf hholds)
    | return_cb hcb => rw [hfn.2] at hcb; cases hcb
    | return_nested_ok _ hretEv hbind =>
      rcases hretEv with ⟨_, rfl⟩
      have hrc := hretC k .void .void h m os (Nat.le_of_lt hk) (Nat.le_refl _) hdep hstat rfl hR hcf hholds
      cases hd : fr.retDst? with
      | none =>
        rw [hd] at hbind hrc
        subst hbind
        exact hrc
      | some d =>
        rw [hd] at hbind hrc
        exact hrc.2 _ hbind
    | return_ub hbad =>
      exfalso
      apply hbad
      refine ⟨.void, ⟨hfrVoid, rfl⟩, ?_⟩
      cases rest with
      | nil => trivial
      | cons caller rs =>
        rw [hfn.2]
        cases hd : fr.retDst? with
        | none => trivial
        | some d =>
          simp only [hd] at hrc0
          obtain ⟨⟨loc', hloc'⟩, _⟩ := hrc0
          simp [hloc']
  wp_switch := by
    intro prog fn cond cases_ v k_ iv Q R env he hai h hwp n F Phi fr rest globals m os
      hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
    obtain ⟨sv, hse, hto⟩ := pureEval_sound (prog := prog) (addrLocals := fr.addrLocals)
      (globals := globals) (m := m) hag he
    have hsai := asInt_sound hto hai
    refine safeRetN_step ⟨_, StmtRel.switch_ok hse hsai⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | switch_ub hbad => rw [hse] at hbad; simp [Option.bind, hsai] at hbad
    | switch_ok hse2 hsai2 =>
      rw [hse] at hse2; cases hse2
      rw [hsai] at hsai2; cases hsai2
      rw [← selectSwitchCase_eq]
      apply hwp k F Phi { fr with rest := .switchBreak :: fr.rest } rest globals m os
        hfn hret hlt hstk hdep hstat hag haddr hcf hholds
      · intro k' fr' env' h' m' os' hk' hfn' hret' hlt' hstk' haddrEq' hrdst' hrest' hnb' hdep' hstat' hag' haddr' hQ' hcf' hholds'
        refine safeRetN_step ⟨_, StmtRel.skip_switchBreak hrest'⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
        intro k'' hk'' s'' hstep2
        cases hstep2 with
        | skip_stmt hfr => rw [hrest'] at hfr; cases hfr
        | skip_loop hfr => rw [hrest'] at hfr; cases hfr
        | skip_exitScope hfr => rw [hrest'] at hfr; cases hfr
        | skip_return_top hfr => rw [hrest'] at hfr; cases hfr
        | skip_return_nested hfr => rw [hrest'] at hfr; cases hfr
        | skip_cb hfr => rw [hrest'] at hfr; cases hfr
        | skip_ub hfr => rw [hrest'] at hfr; cases hfr
        | skip_switchBreak hfr =>
          rw [hrest'] at hfr; cases hfr
          exact hnorm k'' { fr' with rest := fr.rest } env' h' m' os' (by omega)
            hfn' hret' hlt' hstk' haddrEq' hrdst' rfl hnb' hdep' hstat' hag' haddr' hQ' hcf' hholds'
      · intro k' rv av h' m' os' hk' hnb' hdep' hstat' hto' hR' hcf' hholds'
        exact hretC k' rv av h' m' os' (by omega) hnb' hdep' hstat' hto' hR' hcf' hholds'
  wp_call_internal := by
    intro prog fn dst? calleeExpr sym rty ptys va args strs argVals livePtrs exactBlks S Q R env
      ⟨callee, hfind, hSva, hnotaken, hptys, hrty, hbody⟩
      hSptys hSrty hSvaEq hcalE heargs hlenA hvoidDst hcastArgs hcastDst
      h ⟨hlive, hblks, hstrs, ⟨hf1, hrest, hcf1, heq1, hf1eq, ⟨hpre, hcont, hcpre, heq2, hSpre, hK⟩⟩⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm _
    have hcalEval : Eval.evalExpr prog fr.locals fr.addrLocals globals m calleeExpr =
        some (.fnPtr sym (.fnPtr rty ptys va)) := by
      obtain ⟨svC, hseC, htoC⟩ := pureEval_sound (prog := prog) (addrLocals := fr.addrLocals)
        (globals := globals) (m := m) hag hcalE
      cases svC with
      | fnPtr sym' sig' =>
        simp only [toAbsVal, Option.some.injEq, AbsVal.fnPtr.injEq] at htoC
        rcases htoC with ⟨rfl, rfl⟩
        exact hseC
      | void | bool _ | int _ _ | flt _ | ptr _ _ _ | null | undef | agg _ =>
        simp [toAbsVal] at htoC
    obtain ⟨sargs, hsargs, hmapArgs⟩ := evalRichExprList_sound hag haddr hholds
      (hasRoCStr_of_strs hholds hstrs) heargs hlive hblks
    subst hf1eq heq1 heq2
    have hlenSA : sargs.length = argVals.length := mapM_length hmapArgs
    have hpLenEq : (callee.params.map (·.2)).length = ptys.length := by
      rw [← hptys, hSptys]
    have hvaEq : callee.variadic = va := by rw [← hSva, hSvaEq]
    have hlenGen : if callee.variadic then (callee.params.map (·.2)).length ≤ sargs.length
                   else sargs.length = (callee.params.map (·.2)).length := by
      rw [hvaEq, hpLenEq, hlenSA]; exact hlenA
    have hcastCallee : ∀ t v, (t, v) ∈ (callee.params.map (·.2)).zip (argVals.take (callee.params.map (·.2)).length) →
        PureEval.evalCast t v = some v := by
      rw [← hptys, hSptys]; exact hcastArgs
    obtain ⟨coerced, hcoerced, hmapCoerced⟩ := coerceArgs_gen_sound hlenGen hmapArgs hcastCallee
    have hpushLt : m.stackDepth < m.maxStackDepth := by
      have hst := hholds.1
      change m.stackDepth + (Heaplet.op (Heaplet.op (Heaplet.ofStackFuel 1) (Heaplet.op hpre hcont)) F).stackFuel ≤ m.maxStackDepth at hst
      simp only [Heaplet.op, Heaplet.ofStackFuel] at hst
      omega
    have hpush : m.pushFrame = some { m with stackDepth := m.stackDepth + 1 } := by
      simp [Mem.pushFrame, hpushLt]
    have hsigEq : (CTy.fnPtr rty ptys va).unqual =
        .fnPtr callee.retTy (callee.params.map (·.2)) callee.variadic := by
      simp [CTy.unqual, hvaEq, ← hrty, hSrty, ← hptys, hSptys]
    have hlocOk : allocStackLocals prog.tags { m with stackDepth := m.stackDepth + 1 } (fun _ => 0) 0 callee.locals {} [] =
        some ({}, [], { m with stackDepth := m.stackDepth + 1 }) :=
      allocStackLocals_none_taken hnotaken
    refine safeRetN_step ⟨_, StmtRel.call_internal hcalEval hsargs hfind hsigEq hcoerced hpush hlocOk⟩
      Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | call_ext hcal2 _ hnfn =>
      rw [hcalEval] at hcal2; cases hcal2; rw [hfind] at hnfn; cases hnfn
    | call_ext_cb hcal2 _ hnfn =>
      rw [hcalEval] at hcal2; cases hcal2; rw [hfind] at hnfn; cases hnfn
    | call_va hcal2 _ hnfn =>
      rw [hcalEval] at hcal2; cases hcal2; rw [hfind] at hnfn; cases hnfn
    | call_ub hbad =>
      exact False.elim (hbad ⟨sym, .fnPtr rty ptys va, sargs, hcalEval, hsargs,
        Or.inl ⟨callee, coerced, _, fun _ => 0, {}, [], _, hfind, hsigEq, hcoerced, hpush, hlocOk⟩⟩)
    | call_internal hcal2 hsargs2 hfind2 _ hco2 hpush2 hloc2 =>
      rw [hcalEval] at hcal2; cases hcal2
      rw [hsargs] at hsargs2; cases hsargs2
      rw [hfind] at hfind2; cases hfind2
      rw [hcoerced] at hco2; cases hco2
      rw [hpush] at hpush2; cases hpush2
      rw [allocStackLocals_none_taken hnotaken] at hloc2; cases hloc2
      have ⟨hc_restF, hc_f1_restF⟩ := Heaplet.compat_assoc (Heaplet.ofStackFuel 1) (Heaplet.op hpre hcont) F hcf1 hcf
      have ⟨hc_contF, hc_pre_contF⟩ := Heaplet.compat_assoc hpre hcont F hcpre hc_restF
      have hholds_f1 : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofStackFuel 1) (Heaplet.op hpre (Heaplet.op hcont F))) := by
        rw [← Heaplet.op_assoc hpre hcont F hcpre hc_restF,
            ← Heaplet.op_assoc (Heaplet.ofStackFuel 1) (Heaplet.op hpre hcont) F hcf1 hcf]
        exact hholds
      have hholds1 : Heaplet.Holds globals { m with stackDepth := m.stackDepth + 1 }
          (Heaplet.op hpre (Heaplet.op hcont F)) :=
        Heaplet.holds_pushFrame hholds_f1 hpush
      have hpLen : callee.params.length = ptys.length := by
        have := congrArg List.length hptys; simp at this; rw [← hSptys]; omega
      have hcalleeLenGen : if callee.variadic then callee.params.length ≤ argVals.length
                           else argVals.length = callee.params.length := by
        rw [hvaEq, hpLen]; exact hlenA
      have hcastCallee2 : ∀ t v, (t, v) ∈ (callee.params.map (·.2)).zip (argVals.take callee.params.length) →
          PureEval.evalCast t v = some v := by
        have h1 : (callee.params.map (·.2)).length = callee.params.length := List.length_map _
        rw [← h1]; exact hcastCallee
      have hcoLenGe : callee.params.length ≤ coerced.length := by
        have hcm : coerced.length = argVals.length := mapM_length hmapCoerced
        cases hcv : callee.variadic <;> simp [hcv] at hcalleeLenGen <;> omega
      have hmapTake : (coerced.take callee.params.length).mapM toAbsVal = some (argVals.take callee.params.length) := by
        have hsplit : ∀ (m_ : Nat) (xs : List Val) (ys : List AbsVal),
            xs.mapM toAbsVal = some ys → (xs.take m_).mapM toAbsVal = some (ys.take m_) := by
          intro m_
          induction m_ with
          | zero => intro _ _ _; rfl
          | succ m_ ih =>
            intro xs ys hm
            cases xs with
            | nil => cases hm; rfl
            | cons x xs =>
              simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at hm
              cases hx : toAbsVal x with
              | none => simp [hx] at hm
              | some a =>
                simp only [hx] at hm
                cases hxs : xs.mapM toAbsVal with
                | none => simp [hxs] at hm
                | some as =>
                  simp only [hxs, Option.some.injEq] at hm; subst hm
                  simp [List.mapM_cons, hx, ih xs as hxs]
        exact hsplit callee.params.length coerced argVals hmapCoerced
      have hagCallee : EnvAgree
          (AbsEnv.ofFn (fun name => ((callee.params.map (·.1)).zip (argVals.take callee.params.length)).lookup name))
          (Eval.localEnvOfList ((callee.params.map (·.1)).zip (coerced.take callee.params.length))) :=
        envAgree_zip (by simp [hcoLenGe]) hmapTake
      apply hbody argVals hcalleeLenGen hcastCallee2 hpre hSpre k (Heaplet.op hcont F) Phi _ (fr :: rest)
        globals { m with stackDepth := m.stackDepth + 1 } os
        ⟨rfl, rfl⟩ rfl (localTyEnvOfList_getElem? _) (fun _ hx => by cases hx) (by simp; omega) (staticInitOk_pushFrame hstat)
        hagCallee (addrEnvAgree_ofFn _ {}) hc_pre_contF hholds1
      · intro k' fr' _ hpost m' os' hk' hfn' hret' _ hstk' _ hrdst' hrest' hnb' hdep' hstat' _ _ hNormPost hc_post_contF hholdsPost
        cases hvoid : callee.retTy.isVoid with
        | false => simp [hvoid] at hNormPost
        | true =>
          simp only [hvoid, ↓reduceIte] at hNormPost
          have hdstNone : dst? = none := hvoidDst (by rw [← hSrty, hrty]; exact hvoid)
          have hfrDstNone : fr'.retDst? = none := hrdst'.trans hdstNone
          have hfrVoid : fr'.retTy.isVoid = true := by rw [hret']; exact hvoid
          refine safeRetN_step ⟨_, StmtRel.skip_return_nested hrest' hfrVoid hfrDstNone hfn'.2⟩
            Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
          intro k'' hk'' s'' hstep2
          cases hstep2 with
          | skip_stmt hfr => rw [hrest'] at hfr; cases hfr
          | skip_loop hfr => rw [hrest'] at hfr; cases hfr
          | skip_switchBreak hfr => rw [hrest'] at hfr; cases hfr
          | skip_exitScope hfr => rw [hrest'] at hfr; cases hfr
          | skip_cb _ hcb => rw [hfn'.2] at hcb; cases hcb
          | skip_ub _ _ hbad =>
            rcases hbad with ⟨hnv, _⟩ | ⟨_, hsome⟩
            · rw [hfrVoid] at hnv; cases hnv
            · rw [hfrDstNone] at hsome; cases hsome
          | skip_return_nested _ _ _ _ =>
            rw [hstk']
            have hholdsFree : Heaplet.Holds globals (m'.freeStack []) (Heaplet.op hpost (Heaplet.op hcont F)) :=
              Heaplet.holds_freeStack_nil globals m' _ hholdsPost
            have hpos' : 0 < (m'.freeStack []).stackDepth := by
              simp only [Mem.freeStack]; simp at hdep'; omega
            have hholdsPop := Heaplet.holds_popFrame hholdsFree hpos'
            obtain ⟨hc_f1_post, hcomb1, hc_new_F, hholdsRet⟩ :=
              repack_call_return hc_contF hc_post_contF hholdsPop
            have hQret := hK .void (Heaplet.op (Heaplet.ofStackFuel 1) hpost) hcomb1
              ⟨Heaplet.ofStackFuel 1, hpost, hc_f1_post, rfl, rfl, hNormPost⟩
            simp only [hdstNone] at hQret
            have hdepRet : rest.length < (m'.freeStack []).popFrame.stackDepth := by
              simp only [Mem.freeStack, Mem.popFrame]; simp at hdep'; omega
            exact hnorm k'' fr env _ (m'.freeStack []).popFrame os' (by omega)
              hfn hret hlt rfl rfl rfl rfl hnb' hdepRet (staticInitOk_popFreeNil hstat') hag haddr hQret hc_new_F hholdsRet
      · intro k' rv av hpost m' os' hk' hnb' hdep' hstat' hto hSpost hc_post_contF hholdsPost
        have hholdsFree : Heaplet.Holds globals (m'.freeStack []) (Heaplet.op hpost (Heaplet.op hcont F)) :=
          Heaplet.holds_freeStack_nil globals m' _ hholdsPost
        have hpos' : 0 < (m'.freeStack []).stackDepth := by
          simp only [Mem.freeStack]; simp at hdep'; omega
        have hholdsPop := Heaplet.holds_popFrame hholdsFree hpos'
        obtain ⟨hc_f1_post, hcomb1, hc_new_F, hholdsRet⟩ :=
          repack_call_return hc_contF hc_post_contF hholdsPop
        have hQret := hK av (Heaplet.op (Heaplet.ofStackFuel 1) hpost) hcomb1
          ⟨Heaplet.ofStackFuel 1, hpost, hc_f1_post, rfl, rfl, hSpost⟩
        have hdepRet : rest.length < (m'.freeStack []).popFrame.stackDepth := by
          simp only [Mem.freeStack, Mem.popFrame]; simp at hdep'; omega
        have hstatRet := staticInitOk_popFreeNil hstat'
        cases hdst : dst? with
        | none =>
          simp only [hdst] at hQret
          exact hnorm k' fr env _ (m'.freeStack []).popFrame os' (by omega)
            hfn hret hlt rfl rfl rfl rfl hnb' hdepRet hstatRet hag haddr hQret hc_new_F hholdsRet
        | some d =>
          simp only [hdst] at hQret
          obtain ⟨sv', hsc', hto'⟩ := castLocal_sound (locals := fr.locals) hlt hto (hcastDst d hdst av hpost hSpost)
          refine ⟨⟨fr.locals.insert d sv', hsc'⟩, ?_⟩
          intro loc' hset
          rw [hsc'] at hset; cases hset
          exact hnorm k' { fr with locals := fr.locals.insert d sv' } (env.update d av) _
            (m'.freeStack []).popFrame os' (by omega)
            hfn hret hlt rfl rfl rfl rfl hnb' hdepRet hstatRet (envAgree_update hag hto') (addrEnvAgree_update haddr) hQret hc_new_F hholdsRet
  wp_call_ext := by
    intro prog fn dst? calleeExpr sym rty ptys va args strs argVals livePtrs exactBlks S Q R env
      hnfn hextValid hSptys hSrty hSva hcalE heargs hlenA hcastArgs hcastDst
      h ⟨hlive, hblks, hstrs, ⟨hpre, hcont, hcpre, heq, hSpre, hK⟩⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm _
    have hcalEval : Eval.evalExpr prog fr.locals fr.addrLocals globals m calleeExpr =
        some (.fnPtr sym (.fnPtr rty ptys va)) := by
      obtain ⟨svC, hseC, htoC⟩ := pureEval_sound (prog := prog) (addrLocals := fr.addrLocals)
        (globals := globals) (m := m) hag hcalE
      cases svC with
      | fnPtr sym' sig' =>
        simp only [toAbsVal, Option.some.injEq, AbsVal.fnPtr.injEq] at htoC
        rcases htoC with ⟨rfl, rfl⟩
        exact hseC
      | void | bool _ | int _ _ | flt _ | ptr _ _ _ | null | undef | agg _ =>
        simp [toAbsVal] at htoC
    obtain ⟨sargs, hsargs, hmapArgs⟩ := evalRichExprList_sound hag haddr hholds
      (hasRoCStr_of_strs hholds hstrs) heargs hlive hblks
    subst heq
    have hlenSA : sargs.length = argVals.length := mapM_length hmapArgs
    have hlenGen : if va then ptys.length ≤ sargs.length else sargs.length = ptys.length := by
      cases va <;> simp at hlenA ⊢ <;> omega
    obtain ⟨coerced, hcoerced, hmapCoerced⟩ := coerceArgs_gen_sound hlenGen hmapArgs hcastArgs
    have hsigEq : (CTy.fnPtr rty ptys va).unqual = .fnPtr rty ptys va := rfl
    have ⟨hc_contF, hc_pre_contF⟩ := Heaplet.compat_assoc hpre hcont F hcpre hcf
    have hholds' : Heaplet.Holds globals m (Heaplet.op hpre (Heaplet.op hcont F)) := by
      rwa [← Heaplet.op_assoc hpre hcont F hcpre hcf]
    obtain ⟨hnva, hsigTbl, hextValidBody⟩ := hextValid
    obtain ⟨⟨out0, hout0⟩, hextAll⟩ := hextValidBody globals coerced argVals hpre (Heaplet.op hcont F) m os hmapCoerced hSpre hc_pre_contF hholds'
    have hncf0 : ∀ f a m1 os1 r, out0 ≠ .callFn f a m1 os1 r := by
      intro f a m1 os1 r heq
      obtain ⟨_, _, _, _, _, hok, _⟩ := hextAll out0 hout0
      rw [heq] at hok; cases hok
    refine safeRetN_step ⟨_, StmtRel.call_ext hcalEval hsargs hnfn hsigEq hcoerced hnva hncf0 hout0⟩
      Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | call_internal hcal2 _ hfind2 =>
      rw [hcalEval] at hcal2; cases hcal2; rw [hnfn] at hfind2; cases hfind2
    | call_va hcal2 _ _ _ _ hva =>
      rw [hcalEval] at hcal2; cases hcal2; rw [hnva] at hva; cases hva
    | call_ext_cb hcal2 hsargs2 _ hsig2 hco2 _ hextCb =>
      rw [hcalEval] at hcal2; cases hcal2
      rw [hsargs] at hsargs2; cases hsargs2
      simp only [CTy.unqual, CTy.fnPtr.injEq] at hsig2
      rcases hsig2 with ⟨rfl, rfl, rfl⟩
      rw [hcoerced] at hco2; cases hco2
      obtain ⟨_, _, _, _, _, hok, _⟩ := hextAll _ hextCb
      cases hok
    | call_ub hbad =>
      exact False.elim (hbad ⟨sym, .fnPtr rty ptys va, sargs, hcalEval, hsargs,
        Or.inr ⟨rty, ptys, va, coerced, hnfn, hsigEq, hcoerced⟩⟩)
    | call_ext hcal2 hsargs2 _ hsig2 hco2 _ _ hextOut =>
      rw [hcalEval] at hcal2; cases hcal2
      rw [hsargs] at hsargs2; cases hsargs2
      simp only [CTy.unqual, CTy.fnPtr.injEq] at hsig2
      rcases hsig2 with ⟨rfl, rfl, rfl⟩
      rw [hcoerced] at hco2; cases hco2
      obtain ⟨rv, av, hpost, m', os', hout, hto, hSpost, hc_post_contF, hholdsPost, hstackEq, hnb', hpresRo⟩ :=
        hextAll _ hextOut
      subst hout
      have hcFcont := Heaplet.compat_symm _ _ hc_contF
      have hFcont_post : Heaplet.compat (Heaplet.op F hcont) hpost := by
        have := Heaplet.compat_symm _ _ hc_post_contF
        rwa [Heaplet.op_comm F hcont hcFcont]
      have ⟨hc_cont_post, hc_F_contpost⟩ := Heaplet.compat_assoc F hcont hpost hcFcont hFcont_post
      have hQret := hK av hpost hc_cont_post hSpost
      have hc_new_F : Heaplet.compat (Heaplet.op hcont hpost) F := Heaplet.compat_symm _ _ hc_F_contpost
      have hholdsRet : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op hcont hpost) F) := by
        have hcpF := Heaplet.compat_assoc hcont hpost F hc_cont_post hc_new_F
        have hheq : Heaplet.op (Heaplet.op hcont hpost) F = Heaplet.op hpost (Heaplet.op hcont F) := by
          rw [Heaplet.op_assoc hcont hpost F hc_cont_post hc_new_F,
              Heaplet.op_comm hcont (Heaplet.op hpost F) hcpF.2,
              Heaplet.op_assoc hpost F hcont hcpF.1 (Heaplet.compat_symm _ _ hcpF.2),
              Heaplet.op_comm F hcont hcFcont]
        rwa [hheq]
      have hstat' : Eval.StaticInitOk prog m' ∧ NoSig (os.sealSig (isSigExt sym.name) os') := ⟨fun bs hbs =>
        let ⟨b, hro⟩ := hstat.1 bs hbs
        ⟨b, hpresRo b bs hro⟩, noSig_sealSig hstat.2 fun hs =>
          hsigTbl hs coerced argVals hpre m os rv m' os' hmapCoerced hSpre hextOut hstat.2.1⟩
      have hdep' : rest.length < m'.stackDepth := by rw [hstackEq]; exact hdep
      cases hdst : dst? with
      | none =>
        simp only [hdst] at hQret
        exact hnorm k fr env _ m' _ (Nat.le_of_lt hk)
          hfn hret hlt rfl rfl rfl rfl hnb' hdep' hstat' hag haddr hQret hc_new_F hholdsRet
      | some d =>
        simp only [hdst] at hQret
        obtain ⟨sv', hsc', hto'⟩ := castLocal_sound (locals := fr.locals) hlt hto (hcastDst d hdst av hpost hSpost)
        simp only [hsc']
        exact hnorm k { fr with locals := fr.locals.insert d sv' } (env.update d av) _ m' _ (Nat.le_of_lt hk)
          hfn hret hlt rfl rfl rfl rfl hnb' hdep' hstat' (envAgree_update hag hto') (addrEnvAgree_update haddr) hQret hc_new_F hholdsRet
  wp_call_ext_exit := by
    intro prog fn dst? calleeExpr sym rty ptys va args strs argVals livePtrs exactBlks pre Q R env
      hnfn hextExit hcalE heargs hlenA hcastArgs
      h ⟨hlive, hblks, hstrs, ⟨hpre, hcont, hcpre, heq, hSpre, _⟩⟩
      n F Phi fr rest globals m os _ _ _ _ _ _ hag haddr hcf hholds _ _
    have hcalEval : Eval.evalExpr prog fr.locals fr.addrLocals globals m calleeExpr =
        some (.fnPtr sym (.fnPtr rty ptys va)) := by
      obtain ⟨svC, hseC, htoC⟩ := pureEval_sound (prog := prog) (addrLocals := fr.addrLocals)
        (globals := globals) (m := m) hag hcalE
      cases svC with
      | fnPtr sym' sig' =>
        simp only [toAbsVal, Option.some.injEq, AbsVal.fnPtr.injEq] at htoC
        rcases htoC with ⟨rfl, rfl⟩
        exact hseC
      | void | bool _ | int _ _ | flt _ | ptr _ _ _ | null | undef | agg _ =>
        simp [toAbsVal] at htoC
    obtain ⟨sargs, hsargs, hmapArgs⟩ := evalRichExprList_sound hag haddr hholds
      (hasRoCStr_of_strs hholds hstrs) heargs hlive hblks
    subst heq
    have hlenSA : sargs.length = argVals.length := mapM_length hmapArgs
    have hlenGen : if va then ptys.length ≤ sargs.length else sargs.length = ptys.length := by
      cases va <;> simp at hlenA ⊢ <;> omega
    obtain ⟨coerced, hcoerced, hmapCoerced⟩ := coerceArgs_gen_sound hlenGen hmapArgs hcastArgs
    have hsigEq : (CTy.fnPtr rty ptys va).unqual = .fnPtr rty ptys va := rfl
    have ⟨_, hc_pre_contF⟩ := Heaplet.compat_assoc hpre hcont F hcpre hcf
    have hholds' : Heaplet.Holds globals m (Heaplet.op hpre (Heaplet.op hcont F)) := by
      rwa [← Heaplet.op_assoc hpre hcont F hcpre hcf]
    obtain ⟨hnva, hextBody⟩ := hextExit
    obtain ⟨⟨out0, hout0⟩, hextAll⟩ := hextBody globals coerced argVals hpre (Heaplet.op hcont F) m os hmapCoerced hSpre hc_pre_contF hholds'
    have hncf0 : ∀ f a m1 os1 r, out0 ≠ .callFn f a m1 os1 r := by
      intro f a m1 os1 r heq; obtain ⟨_, _, _, hex⟩ := hextAll out0 hout0; rw [heq] at hex; cases hex
    refine safeRetN_step ⟨_, StmtRel.call_ext hcalEval hsargs hnfn hsigEq hcoerced hnva hncf0 hout0⟩
      Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k _ s' hstep
    cases hstep with
    | call_internal hcal2 _ hfind2 =>
      rw [hcalEval] at hcal2; cases hcal2; rw [hnfn] at hfind2; cases hfind2
    | call_va hcal2 _ _ _ _ hva =>
      rw [hcalEval] at hcal2; cases hcal2; rw [hnva] at hva; cases hva
    | call_ext_cb hcal2 hsargs2 _ hsig2 hco2 _ hextCb =>
      rw [hcalEval] at hcal2; cases hcal2; rw [hsargs] at hsargs2; cases hsargs2
      simp only [CTy.unqual, CTy.fnPtr.injEq] at hsig2; rcases hsig2 with ⟨rfl, rfl, rfl⟩
      rw [hcoerced] at hco2; cases hco2
      obtain ⟨_, _, _, hex⟩ := hextAll _ hextCb; cases hex
    | call_ub hbad =>
      exact False.elim (hbad ⟨sym, .fnPtr rty ptys va, sargs, hcalEval, hsargs,
        Or.inr ⟨rty, ptys, va, coerced, hnfn, hsigEq, hcoerced⟩⟩)
    | call_ext hcal2 hsargs2 _ hsig2 hco2 _ _ hextOut =>
      rw [hcalEval] at hcal2; cases hcal2; rw [hsargs] at hsargs2; cases hsargs2
      simp only [CTy.unqual, CTy.fnPtr.injEq] at hsig2; rcases hsig2 with ⟨rfl, rfl, rfl⟩
      rw [hcoerced] at hco2; cases hco2
      obtain ⟨c, m', os', hex⟩ := hextAll _ hextOut
      subst hex
      exact safeRetN_exited c m' os' k
  wp_scope := by
    intro prog fn decls body Q R env hnotaken
    dsimp only
    intro h hbody n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
    have hlocOk : allocStackLocals prog.tags m (fun _ => 0) 0 decls fr.addrLocals [] =
        some (fr.addrLocals, [], m) :=
      allocStackLocals_none_taken hnotaken
    refine safeRetN_step ⟨_, StmtRel.scope_enter hlocOk⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | scope_ub hbad =>
      exact False.elim (hbad ⟨fun _ => 0, fr.addrLocals, [], m, hlocOk⟩)
    | scope_enter hloc =>
      rw [allocStackLocals_none_taken hnotaken] at hloc
      cases hloc
      have hltScope : ∀ x, (Eval.pushLocalTys decls fr.localTys)[x]? = (fnLocalTys (fnScope fn decls)).lookup x := by
        intro x; rw [pushLocalTys_getElem?, hlt]; simp only [fnLocalTys, fnScope, List.append_assoc, lookup_append_eq]
        cases List.lookup x (decls.map fun d => (d.name, d.ty)) <;> rfl
      have hagIn := envAgree_clearNames (decls.map (·.name)) hag
      apply hbody k F Phi
        { fr with
          locals := Eval.clearScopeLocals (decls.map (·.name)) fr.locals
          localTys := Eval.pushLocalTys decls fr.localTys
          stackBlks := [] ++ fr.stackBlks
          rest := .exitScope [] (decls.map (·.name)) fr.locals fr.addrLocals fr.localTys body :: fr.rest }
        rest globals m os hfn hret hltScope hstk hdep hstat hagIn (addrEnvAgree_clearVals _ haddr) hcf hholds
      · intro k' fr' env' h' m' os' hk' hfn' hret' _ hstk' _ hrdst' hrest' hnb' hdep' hstat' hag' _ hQ' hcf' hholds'
        refine safeRetN_step ⟨_, StmtRel.skip_exitScope hrest'⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
        intro k'' hk'' s'' hstep2
        cases hstep2 with
        | skip_stmt hfr => rw [hrest'] at hfr; cases hfr
        | skip_loop hfr => rw [hrest'] at hfr; cases hfr
        | skip_switchBreak hfr => rw [hrest'] at hfr; cases hfr
        | skip_return_top hfr => rw [hrest'] at hfr; cases hfr
        | skip_return_nested hfr => rw [hrest'] at hfr; cases hfr
        | skip_cb hfr => rw [hrest'] at hfr; cases hfr
        | skip_ub hfr => rw [hrest'] at hfr; cases hfr
        | skip_exitScope hfr =>
          rw [hrest'] at hfr; cases hfr
          have hfreeNil : m'.freeStack [] = m' := by cases m'; simp [Mem.freeStack, Mem.freeStackArr]
          rw [hfreeNil]
          have hstkEq : fr'.stackBlks.filter (fun b => !([].contains b)) = fr.stackBlks := by
            rw [filter_not_contains_nil, hstk']; rfl
          have hagOut := envAgree_restoreScope (decls.map (·.name)) hag hag'
          exact hnorm k'' _ _ h' m' os' (by omega)
            hfn' hret' hlt hstkEq rfl hrdst' rfl hnb' hdep' hstat' hagOut haddr hQ' hcf' hholds'
      · intro k' rv av h' m' os' hk' hnb' hdep' hstat' hto' hR' hcf' hholds'
        exact hretC k' rv av h' m' os' (by omega) hnb' hdep' hstat' hto' hR' hcf' hholds'
  wp_scope_addr := by
    intro prog fn d body Q R env hd
    dsimp only
    intro hszLt h hbody n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
    let sz := max 1 (sizeofTy prog.tags d.ty)
    let al := max 1 (alignofTy prog.tags d.ty)
    have hszP : sz < ptrDiffLimit := by simpa [ptrDiffLimit] using hszLt
    have halP : 0 < al := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 _)
    let pb0 := m.pickBase 0 sz al halP
    have hloc0 : allocStackLocals prog.tags m (fun _ => 0) 0 [d] fr.addrLocals [] =
        some (fr.addrLocals.insert d.name (m.nextBlock, d.ty), [m.nextBlock],
          (m.alloc sz al .rw .stack pb0.1 (fun _ => .undef) hszP halP pb0.2.1 pb0.2.2.1 pb0.2.2.2).2) := by
      have harr : Array.replicate sz MemByte.undef = Array.ofFn (n := sz) (fun _ => MemByte.undef) := by
        apply Array.ext <;> simp
      simp [allocStackLocals, hd, sz, al, hszP, halP, pb0, Mem.alloc, Mem.allocArr, Mem.nextBlock, harr]
    refine safeRetN_step ⟨_, StmtRel.scope_enter hloc0⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | scope_ub hbad => exact False.elim (hbad ⟨fun _ => 0, _, _, _, hloc0⟩)
    | scope_enter hloc =>
      rename_i base addr' newBlks m1
      let pb := m.pickBase (base 0) sz al halP
      have hloc' : some (fr.addrLocals.insert d.name ((m.alloc sz al .rw .stack pb.1 (fun _ => .undef) hszP halP pb.2.1 pb.2.2.1 pb.2.2.2).1, d.ty),
          [(m.alloc sz al .rw .stack pb.1 (fun _ => .undef) hszP halP pb.2.1 pb.2.2.1 pb.2.2.2).1],
          (m.alloc sz al .rw .stack pb.1 (fun _ => .undef) hszP halP pb.2.1 pb.2.2.1 pb.2.2.2).2) = some (addr', newBlks, m1) := by
        have harr : Array.replicate sz MemByte.undef = Array.ofFn (n := sz) (fun _ => MemByte.undef) := by
          apply Array.ext <;> simp
        simpa [allocStackLocals, hd, sz, al, hszP, halP, pb, Mem.alloc, Mem.allocArr, harr] using hloc
      simp only [Option.some.injEq, Prod.mk.injEq] at hloc'
      rcases hloc' with ⟨rfl, rfl, rfl⟩
      let bid := m.nextBlock
      let m1' := (m.alloc sz al .rw .stack pb.1 (fun _ => .undef) hszP halP pb.2.1 pb.2.2.1 pb.2.2.2).2
      let bm : BlockMeta := ⟨sz, al, .rw, pb.1, []⟩
      let initBs : List MemByte := (List.range sz).map (fun _ => .undef)
      let hAlloc := Heaplet.op (Heaplet.ofAllocBlk bid .stack bm) (Heaplet.ofBytesOnly bid 0 initBs)
      have hallocEq : m.alloc sz al .rw .stack pb.1 (fun _ => .undef) hszP halP pb.2.1 pb.2.2.1 pb.2.2.2 = (bid, m1') := rfl
      obtain ⟨hcAB, hcAlloc_hF, hholdsAlloc, hsd1, hpresRo1⟩ :=
        Heaplet.holds_alloc_block hholds hallocEq
      have hcFh := Heaplet.compat_symm _ _ hcf
      have hFh_alloc : Heaplet.compat (Heaplet.op F h) hAlloc := by
        have := Heaplet.compat_symm _ _ hcAlloc_hF
        rwa [Heaplet.op_comm F h hcFh]
      have ⟨hc_h_alloc, hc_F_halloc⟩ := Heaplet.compat_assoc F h hAlloc hcFh hFh_alloc
      have hc_halloc_F := Heaplet.compat_symm _ _ hc_F_halloc
      have hholds1 : Heaplet.Holds globals m1' (Heaplet.op (Heaplet.op h hAlloc) F) := by
        have heqH : Heaplet.op (Heaplet.op h hAlloc) F = Heaplet.op hAlloc (Heaplet.op h F) := by
          have hc_alloc_F : Heaplet.compat hAlloc F :=
            Heaplet.compat_symm _ _ (Heaplet.compat_assoc h F hAlloc hcf (Heaplet.compat_symm _ _ hcAlloc_hF)).1
          rw [Heaplet.op_comm hAlloc (Heaplet.op h F) hcAlloc_hF,
              Heaplet.op_assoc h F hAlloc hcf (Heaplet.compat_symm _ _ hcAlloc_hF),
              Heaplet.op_assoc h hAlloc F hc_h_alloc hc_halloc_F,
              Heaplet.op_comm hAlloc F hc_alloc_F]
        rwa [heqH]
      have hAllocPred : (@IProp.sep Heaplet _ (c99BlockOwned bid .stack sz)
          (c99ByteSlice bid 0 (List.replicate sz none))) hAlloc := by
        refine ⟨Heaplet.ofAllocBlk bid .stack bm, Heaplet.ofBytesOnly bid 0 initBs, hcAB, rfl,
          ⟨bm, rfl, rfl, rfl, halP, (fun h => by cases h), rfl⟩,
          ⟨by omega, initBs, ⟨by simp [initBs], fun i hi => by simp⟩, rfl⟩⟩
      have hltScope : ∀ x, (Eval.pushLocalTys [d] fr.localTys)[x]? = (fnLocalTys (fnScope fn [d])).lookup x := by
        intro x; rw [pushLocalTys_getElem?, hlt]; simp only [fnLocalTys, fnScope, List.append_assoc, lookup_append_eq]
        cases List.lookup x ([d].map fun d => (d.name, d.ty)) <;> rfl
      have hm1Nb : m1'.nextBlock = m.nextBlock + 1 := by simp [m1', Mem.alloc, Mem.allocArr, Mem.nextBlock]
      have hstk1 : ∀ x ∈ [bid] ++ fr.stackBlks, x < m1'.nextBlock := by
        intro x hx
        simp only [List.singleton_append, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · rw [hm1Nb]; exact Nat.lt_succ_self _
        · rw [hm1Nb]; exact Nat.lt_succ_of_lt (hstk x hx')
      have hstat1 : Eval.StaticInitOk prog m1' ∧ NoSig _ := ⟨fun bs hbs =>
        let ⟨rb, hro⟩ := hstat.1 bs hbs
        ⟨rb, hpresRo1 rb bs hro⟩, hstat.2⟩
      have hagIn := envAgree_clearNames [d.name] hag
      have haddrIn : AddrEnvAgree ((env.clearVals [d.name]).updateAddr d.name bid sz) (fr.addrLocals.insert d.name (bid, d.ty)) :=
        addrEnvAgree_updateAddr (addrEnvAgree_clearVals [d.name] haddr)
      have hwpBody := hbody bid hAlloc hc_h_alloc hAllocPred
      apply hwpBody k F Phi
        { fr with
          locals := Eval.clearScopeLocals [d.name] fr.locals
          localTys := Eval.pushLocalTys [d] fr.localTys
          addrLocals := fr.addrLocals.insert d.name (bid, d.ty)
          stackBlks := [bid] ++ fr.stackBlks
          rest := .exitScope [bid] [d.name] fr.locals fr.addrLocals fr.localTys body :: fr.rest }
        rest globals m1' os hfn hret hltScope hstk1 (by rw [hsd1]; exact hdep) hstat1 hagIn haddrIn hc_halloc_F hholds1
      · intro k' fr' env' h' m' os' hk' hfn' hret' _ hstk' _ hrdst' hrest' hnb' hdep' hstat' hag' _
          ⟨hClean, hQ, hcCQ, heq', ⟨hBlk, hSl, hcBS, heqC, ⟨bm', hbmSz, _, _, _, _, hBlkEq⟩, ⟨bs', hbsLen, _, raw', ⟨hrLen, _⟩, hSlEq⟩⟩, hQPred⟩
          hc' hholds'
        change hSl = Heaplet.ofBytesOnly bid 0 raw' at hSlEq
        change hClean = Heaplet.op hBlk hSl at heqC
        change h' = Heaplet.op hClean hQ at heq'
        subst hBlkEq hSlEq heqC heq'
        refine safeRetN_step ⟨_, StmtRel.skip_exitScope hrest'⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
        intro k'' hk'' s'' hstep2
        cases hstep2 with
        | skip_stmt hfr => rw [hrest'] at hfr; cases hfr
        | skip_loop hfr => rw [hrest'] at hfr; cases hfr
        | skip_switchBreak hfr => rw [hrest'] at hfr; cases hfr
        | skip_return_top hfr => rw [hrest'] at hfr; cases hfr
        | skip_return_nested hfr => rw [hrest'] at hfr; cases hfr
        | skip_cb hfr => rw [hrest'] at hfr; cases hfr
        | skip_ub hfr => rw [hrest'] at hfr; cases hfr
        | skip_exitScope hfr =>
          rw [hrest'] at hfr; cases hfr
          have ⟨hc_QF, hc_C_QF⟩ := Heaplet.compat_assoc _ hQ F hcCQ hc'
          have hholdsC : Heaplet.Holds globals m'
              (Heaplet.op (Heaplet.op (Heaplet.ofAllocBlk bid .stack bm') (Heaplet.ofBytesOnly bid 0 raw')) (Heaplet.op hQ F)) := by
            rwa [← Heaplet.op_assoc _ hQ F hcCQ hc']
          obtain ⟨blkD, hblkD, hdomD, _, _, hholdsDrop, hsdDrop, hpresRoDrop⟩ :=
            Heaplet.holds_dropBlock (by omega : raw'.length = bm'.size) hc_C_QF hholdsC
          rw [Heaplet.freeStack_singleton_eq_dropBlock hblkD hdomD]
          have hstkEq : fr'.stackBlks.filter (fun x => !([bid].contains x)) = fr.stackBlks := by
            rw [hstk']
            exact filter_not_contains_singleton_of_not_mem bid fr.stackBlks (fun x hx => Nat.ne_of_lt (hstk x hx))
          have hnbOut : m.nextBlock ≤ (m'.dropBlock bid).nextBlock := by
            simp only [Mem.dropBlock, Mem.nextBlock, Array.size_setIfInBounds]
            exact Nat.le_trans (Nat.le_add_right m.nextBlock 1) (by rw [← hm1Nb]; exact hnb')
          have hstatOut : Eval.StaticInitOk prog (m'.dropBlock bid) ∧ NoSig _ := ⟨fun bs hbs =>
            let ⟨rb, hro⟩ := hstat'.1 bs hbs
            ⟨rb, hpresRoDrop rb bs hro⟩, hstat'.2⟩
          have hagOut := envAgree_restoreScope [d.name] hag hag'
          exact hnorm k'' _ _ hQ (m'.dropBlock bid) os' (by omega)
            hfn' hret' hlt hstkEq rfl hrdst' rfl hnbOut (by rw [hsdDrop]; exact hdep') hstatOut hagOut haddr hQPred hc_QF hholdsDrop
      · intro k' rv av h' m' os' hk' hnb' hdep' hstat' hto'
          ⟨hClean, hR, hcCR, heq', ⟨hBlk, hSl, hcBS, heqC, ⟨bm', hbmSz, _, _, _, _, hBlkEq⟩, ⟨bs', hbsLen, _, raw', ⟨hrLen, _⟩, hSlEq⟩⟩, hRPred⟩
          hc' hholds'
        change hSl = Heaplet.ofBytesOnly bid 0 raw' at hSlEq
        change hClean = Heaplet.op hBlk hSl at heqC
        change h' = Heaplet.op hClean hR at heq'
        subst hBlkEq hSlEq heqC heq'
        have ⟨hc_RF, hc_C_RF⟩ := Heaplet.compat_assoc _ hR F hcCR hc'
        have hholdsC : Heaplet.Holds globals m'
            (Heaplet.op (Heaplet.op (Heaplet.ofAllocBlk bid .stack bm') (Heaplet.ofBytesOnly bid 0 raw')) (Heaplet.op hR F)) := by
          rwa [← Heaplet.op_assoc _ hR F hcCR hc']
        obtain ⟨blkD, hblkD, hdomD, _, _, hholdsDrop, hsdDrop, hpresRoDrop⟩ :=
          Heaplet.holds_dropBlock (by omega : raw'.length = bm'.size) hc_C_RF hholdsC
        have hfreeEq : m'.freeStack (bid :: fr.stackBlks) = (m'.dropBlock bid).freeStack fr.stackBlks := by
          rw [Heaplet.freeStack_cons_eq, Heaplet.freeStack_singleton_eq_dropBlock hblkD hdomD]
        have hnbOut : m.nextBlock ≤ (m'.dropBlock bid).nextBlock := by
          simp only [Mem.dropBlock, Mem.nextBlock, Array.size_setIfInBounds]
          exact Nat.le_trans (Nat.le_add_right m.nextBlock 1) (by rw [← hm1Nb]; exact hnb')
        have hstatOut : Eval.StaticInitOk prog (m'.dropBlock bid) ∧ NoSig _ := ⟨fun bs hbs =>
          let ⟨rb, hro⟩ := hstat'.1 bs hbs
          ⟨rb, hpresRoDrop rb bs hro⟩, hstat'.2⟩
        have hrc := hretC k' rv av hR (m'.dropBlock bid) os' (by omega) hnbOut
          (by rw [hsdDrop]; exact hdep') hstatOut hto' hRPred hc_RF hholdsDrop
        simpa [hfreeEq] using hrc
  wp_load_ptr := by
    intro prog fn dst addr strs livePtrs exactBlks ty b off lo hi v v' Q R env
      he hoff hlo hhi hcast h ⟨hlive, hblks, hstrs, hLiveP, ⟨hpt, hrest, hcpt, heq, hPT, _⟩, hQ⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm _
    obtain ⟨svAddr, hseAddr, htoAddr⟩ := evalRichExpr_sound hag haddr hholds
      (hasRoCStr_of_strs hholds hstrs) he hlive hblks
    obtain ⟨blkL, hblkL, hhiSz⟩ := holds_of_c99LivePtr hholds hLiveP
    cases svAddr with
    | ptr b' so ssub =>
      simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at htoAddr
      rcases htoAddr with ⟨hbEq, rfl, rfl, rfl⟩
      subst b'
      subst heq
      rcases hPT with ⟨_, hszPos, bm, bs, hlenBs, hhiBm, halMod, _, ⟨sv, hdec, htoSv⟩, rfl⟩
      have hholdsPt : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytes b so.toInt.toNat bs bm) (Heaplet.op hrest F)) := by
        rwa [← Heaplet.op_assoc _ hrest F hcpt hcf]
      have hhiBmSub : ssub.hi ≤ bm.size := by
        obtain ⟨blkP, hblkP, hbSzP, _⟩ := hholdsPt.2.2.2.2.1 b bm (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofBytes])
        rw [hblkL] at hblkP; cases hblkP; omega
      obtain ⟨blk, hblk, hbSz, _, _, hbBase, hrdBytes⟩ :=
        Heaplet.readBytes_ofBytes hholdsPt (sub := ssub) hlo (by rw [hlenBs]; exact hhi) hhiBmSub
      have hsoEq : so = Int64.ofInt so.toInt.toNat := int64_eq_ofInt_toNat hoff
      have hoffLt : so.toInt.toNat < 2 ^ 63 := by
        have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
      have hal : Mem.isAligned blk so (alignofTy prog.tags ty.unqual) = true := by
        rw [hsoEq]; exact isAligned_of_nat hoffLt (alignofTy_pos prog.tags ty.unqual) (by rwa [hbBase])
      have hrdTyped : m.readTyped prog.tags b so ssub ty = some sv :=
        readTyped_of_decode hblk hszPos hal (by rw [hsoEq, ← hlenBs]; exact hrdBytes) hdec
      obtain ⟨sv', hsc, hto'⟩ := castLocal_sound (locals := fr.locals) hlt htoSv hcast
      refine safeRetN_step ⟨_, StmtRel.load_ok hseAddr hrdTyped hsc⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
      intro k hk s' hstep
      cases hstep with
      | load_ub hbad => exact False.elim (hbad ⟨b, so, ssub, sv, _, hseAddr, hrdTyped, hsc⟩)
      | load_ok ha2 hrd2 hset2 =>
        rw [hseAddr] at ha2; cases ha2
        rw [hrdTyped] at hrd2; cases hrd2
        rw [hsc] at hset2; cases hset2
        exact hnorm k { fr with locals := fr.locals.insert dst sv' } (env.update dst v') _ m os
          (Nat.le_of_lt hk) hfn hret hlt rfl rfl rfl rfl (Nat.le_refl _) hdep hstat
          (envAgree_update hag hto') (addrEnvAgree_update haddr) hQ hcf hholds
    | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ =>
      simp [toAbsVal] at htoAddr
  wp_store_ptr := by
    intro prog fn addr strs livePtrs exactBlks ty val b off lo hi oldV? v v' Q R env
      he hval hcastV hnotF32 hnc hoff hlo hhi h ⟨hlive, hblks, hstrs, hLiveP, ⟨hpt, hk, hcpt, heq, hPT, hCont⟩⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm _
    obtain ⟨svAddr, hseAddr, htoAddr⟩ := evalRichExpr_sound hag haddr hholds
      (hasRoCStr_of_strs hholds hstrs) he hlive hblks
    obtain ⟨blkL, hblkL, hhiSz⟩ := holds_of_c99LivePtr hholds hLiveP
    cases svAddr with
    | ptr b' so ssub =>
      simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at htoAddr
      rcases htoAddr with ⟨hbEq, rfl, rfl, rfl⟩
      subst b'
      subst heq
      rcases hPT with ⟨_, hszPos, bm, oldBs, hlenOld, hhiBm, halMod, hpermRw, _, rfl⟩
      have ⟨hc_kF, hc_pt_kF⟩ := Heaplet.compat_assoc (Heaplet.ofBytes b so.toInt.toNat oldBs bm) hk F hcpt hcf
      have hholds' : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytes b so.toInt.toNat oldBs bm) (Heaplet.op hk F)) := by
        rwa [← Heaplet.op_assoc _ hk F hcpt hcf]
      obtain ⟨sv, hseVal, htoVal⟩ := pureEval_sound (prog := prog)
        (addrLocals := fr.addrLocals) (globals := globals) (m := m) hag hval
      obtain ⟨sv', hcastSv, htoSv'⟩ := pureCast_sound htoVal hcastV
      obtain ⟨newBs, henc⟩ := evalCast_encodeVal prog.tags hszPos htoVal hcastSv
      have hlenNew : newBs.length = oldBs.length := (encodeVal_length prog.tags henc).trans hlenOld.symm
      have hdecNew : decodeVal ty newBs = some sv' := decodeVal_encodeVal henc (val_not_f32_of_abs htoSv' hnotF32)
      have ⟨blk, hblk, hbSz, _, _, hbBase, _⟩ := hholds'.2.2.2.2.1 b bm (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofBytes])
      have hhiBmSub : ssub.hi ≤ bm.size := by rw [hblkL] at hblk; cases hblk; omega
      obtain ⟨m', hwrBytes, hc_new_kF, hholdsNew, hsdEq, hpresRo⟩ :=
        Heaplet.writeBytes_ofBytes hc_pt_kF hholds' (hpermRw hnc).1 (hpermRw hnc).2 hlenNew (sub := ssub)
          hlo (by rw [hlenNew, hlenOld]; exact hhi) hhiBmSub
      have hsoEq : so = Int64.ofInt so.toInt.toNat := int64_eq_ofInt_toNat hoff
      have hoffLt : so.toInt.toNat < 2 ^ 63 := by
        have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
      have hal : Mem.isAligned blk so (alignofTy prog.tags ty.unqual) = true := by
        rw [hsoEq]; exact isAligned_of_nat hoffLt (alignofTy_pos prog.tags ty.unqual) (by rwa [hbBase])
      have hwrTyped : m.writeTyped prog.tags b so ssub ty sv' = some m' :=
        writeTyped_of_encode hnc hblk hal henc (by rw [hsoEq]; exact hwrBytes)
      have hnbEq : m'.nextBlock = m.nextBlock := Heaplet.writeBytes_nextBlock hwrBytes
      have hcFk := Heaplet.compat_symm _ _ hc_kF
      have hFk_new : Heaplet.compat (Heaplet.op F hk) (Heaplet.ofBytes b so.toInt.toNat newBs bm) := by
        have := Heaplet.compat_symm _ _ hc_new_kF
        rwa [Heaplet.op_comm F hk hcFk]
      have ⟨hc_k_new, hc_F_knew⟩ := Heaplet.compat_assoc F hk _ hcFk hFk_new
      have hc_knew_F := Heaplet.compat_symm _ _ hc_F_knew
      have hholdsRet : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op hk (Heaplet.ofBytes b so.toInt.toNat newBs bm)) F) := by
        have hknF := Heaplet.compat_assoc hk (Heaplet.ofBytes b so.toInt.toNat newBs bm) F hc_k_new hc_knew_F
        have heqH : Heaplet.op (Heaplet.op hk (Heaplet.ofBytes b so.toInt.toNat newBs bm)) F =
            Heaplet.op (Heaplet.ofBytes b so.toInt.toNat newBs bm) (Heaplet.op hk F) := by
          rw [Heaplet.op_assoc hk _ F hc_k_new hc_knew_F,
              Heaplet.op_comm hk _ hknF.2,
              Heaplet.op_assoc _ F hk hknF.1 (Heaplet.compat_symm _ _ hknF.2),
              Heaplet.op_comm F hk hcFk]
        rwa [heqH]
      have hPT' : c99PointsTo prog.tags b so.toInt ty (some v')
          (Heaplet.ofBytes b so.toInt.toNat newBs bm) :=
        ⟨hoff, hszPos, bm, newBs, encodeVal_length prog.tags henc, hhiBm, halMod, hpermRw, ⟨sv', hdecNew, htoSv'⟩, rfl⟩
      have hQ' := hCont _ hc_k_new hPT'
      have hstat' : Eval.StaticInitOk prog m' ∧ NoSig _ := ⟨fun bs hbs =>
        let ⟨bid, hro⟩ := hstat.1 bs hbs
        ⟨bid, hpresRo bid bs hro⟩, hstat.2⟩
      refine safeRetN_step ⟨_, StmtRel.store_ok hseAddr hseVal hcastSv hwrTyped⟩
        Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
      intro k hkStep s' hstep
      cases hstep with
      | store_ub hbad => exact False.elim (hbad ⟨b, so, ssub, sv, sv', m', hseAddr, hseVal, hcastSv, hwrTyped⟩)
      | store_ok ha2 hv2 hc2 hwr2 =>
        rw [hseAddr] at ha2; cases ha2
        rw [hseVal] at hv2; cases hv2
        rw [hcastSv] at hc2; cases hc2
        rw [hwrTyped] at hwr2; cases hwr2
        exact hnorm k fr env _ m' os (Nat.le_of_lt hkStep) hfn hret hlt rfl rfl rfl rfl
          (by rw [hnbEq]; exact Nat.le_refl _) (by rw [hsdEq]; exact hdep) hstat' hag haddr hQ' hc_knew_F hholdsRet
    | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ =>
      simp [toAbsVal] at htoAddr
  wp_load_byte := by
    intro prog fn dst addr strs livePtrs exactBlks k_ b off lo hi sz byte v' Q R env
      hk8 he hoff hlo hhi hsz hcast h ⟨hlive, hblks, hstrs, hRead, ⟨hsl, hrest, hcsl, heq, hSl, _⟩, hQ⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm _
    obtain ⟨svAddr, hseAddr, htoAddr⟩ := evalRichExpr_sound hag haddr hholds
      (hasRoCStr_of_strs hholds hstrs) he hlive hblks
    obtain ⟨blk, hblk, hbSz⟩ := holds_of_c99ReadableBlock hholds hRead
    cases svAddr with
    | ptr b' so ssub =>
      simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at htoAddr
      rcases htoAddr with ⟨hbEq, rfl, rfl, rfl⟩
      subst b'
      subst heq
      rcases hSl with ⟨_, raw, ⟨hrLen, hrMatch⟩, rfl⟩
      have hrawEq : raw = [.byte byte] := by
        cases raw with
        | nil => simp at hrLen
        | cons x xs =>
          cases xs with
          | cons _ _ => simp at hrLen
          | nil =>
            have h0 := hrMatch 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem?_cons_zero, Option.some.injEq] at h0
            rw [h0]
      subst hrawEq
      have hholdsSl : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytesOnly b so.toInt.toNat [.byte byte]) (Heaplet.op hrest F)) := by
        rwa [← Heaplet.op_assoc _ hrest F hcsl hcf]
      have hrdBytes := Heaplet.readBytes_ofBytesOnly hblk hholdsSl (sub := ssub) hlo hhi (by omega)
      have hsoEq : so = Int64.ofInt so.toInt.toNat := int64_eq_ofInt_toNat hoff
      have hsz1 : sizeofTy prog.tags (CTy.int k_).unqual = 1 := by
        rcases hk8 with rfl | rfl <;> rfl
      have hal1 : alignofTy prog.tags (CTy.int k_).unqual = 1 := by
        rcases hk8 with rfl | rfl <;> rfl
      have hal : Mem.isAligned blk so (alignofTy prog.tags (CTy.int k_).unqual) = true := by
        rw [hal1]; simp [Mem.isAligned, hoff, Nat.mod_one]
      obtain ⟨hdec, htoByte⟩ := decodeVal_byte_ok hk8 byte
      have hrdTyped : m.readTyped prog.tags b so ssub (.int k_) = some (.int k_ (BitVec.ofNat k_.bits byte.toNat)) :=
        readTyped_of_decode hblk (by omega) hal (by rw [hsz1, hsoEq]; exact hrdBytes) hdec
      obtain ⟨sv', hsc, hto'⟩ := castLocal_sound (locals := fr.locals) hlt htoByte hcast
      refine safeRetN_step ⟨_, StmtRel.load_ok hseAddr hrdTyped hsc⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
      intro k hk s' hstep
      cases hstep with
      | load_ub hbad => exact False.elim (hbad ⟨b, so, ssub, _, _, hseAddr, hrdTyped, hsc⟩)
      | load_ok ha2 hrd2 hset2 =>
        rw [hseAddr] at ha2; cases ha2
        rw [hrdTyped] at hrd2; cases hrd2
        rw [hsc] at hset2; cases hset2
        exact hnorm k { fr with locals := fr.locals.insert dst sv' } (env.update dst v') _ m os
          (Nat.le_of_lt hk) hfn hret hlt rfl rfl rfl rfl (Nat.le_refl _) hdep hstat
          (envAgree_update hag hto') (addrEnvAgree_update haddr) hQ hcf hholds
    | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ =>
      simp [toAbsVal] at htoAddr
  wp_store_byte := by
    intro prog fn addr strs livePtrs exactBlks k_ val b off lo hi sz oldByte? v iv Q R env
      hk8 he hval hcastV hoff hlo hhi hsz h ⟨hlive, hblks, hstrs, hWrite, ⟨hsl, hk, hcsl, heq, hSl, hCont⟩⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm _
    obtain ⟨svAddr, hseAddr, htoAddr⟩ := evalRichExpr_sound hag haddr hholds
      (hasRoCStr_of_strs hholds hstrs) he hlive hblks
    obtain ⟨blk, hblk, hbSz, hblkRw, hblkRo⟩ := holds_of_c99WritableBlock hholds hWrite
    cases svAddr with
    | ptr b' so ssub =>
      simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at htoAddr
      rcases htoAddr with ⟨hbEq, rfl, rfl, rfl⟩
      subst b'
      subst heq
      rcases hSl with ⟨_, oldRaw, ⟨hrLen, _⟩, rfl⟩
      have ⟨hc_kF, hc_sl_kF⟩ := Heaplet.compat_assoc (Heaplet.ofBytesOnly b so.toInt.toNat oldRaw) hk F hcsl hcf
      have hholds' : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytesOnly b so.toInt.toNat oldRaw) (Heaplet.op hk F)) := by
        rwa [← Heaplet.op_assoc _ hk F hcsl hcf]
      obtain ⟨sv, hseVal, htoVal⟩ := pureEval_sound (prog := prog)
        (addrLocals := fr.addrLocals) (globals := globals) (m := m) hag hval
      obtain ⟨sv', hcastSv, htoSv'⟩ := pureCast_sound htoVal hcastV
      cases sv' with
      | int k' bv =>
        have hkEq : k' = k_ := by
          simp only [toAbsVal, Option.some.injEq, AbsVal.int.injEq] at htoSv'; exact htoSv'.1
        subst hkEq
        let newByte : UInt8 := UInt8.ofNat (BitVec.ofInt 8 iv).toNat
        have henc : encodeVal (.int k') (.int k' bv) = some [.byte newByte] :=
          encodeVal_byte_ok hk8 bv htoSv'
        obtain ⟨m', hwrBytes, hc_new_kF, hholdsNew, hsdEq, hpresRo⟩ :=
          Heaplet.writeBytes_ofBytesOnly (oldBs := oldRaw) (newBs := [.byte newByte])
            hblk hblkRw hblkRo hc_sl_kF hholds' (by simpa using hrLen.symm) (sub := ssub) hlo hhi (by omega)
        have hsoEq : so = Int64.ofInt so.toInt.toNat := int64_eq_ofInt_toNat hoff
        have hal1 : alignofTy prog.tags (CTy.int k').unqual = 1 := by
          rcases hk8 with rfl | rfl <;> rfl
        have hal : Mem.isAligned blk so (alignofTy prog.tags (CTy.int k').unqual) = true := by
          rw [hal1]; simp [Mem.isAligned, hoff, Nat.mod_one]
        have hwrTyped : m.writeTyped prog.tags b so ssub (.int k') (.int k' bv) = some m' :=
          writeTyped_of_encode rfl hblk hal henc (by rw [hsoEq]; exact hwrBytes)
        have hnbEq : m'.nextBlock = m.nextBlock := Heaplet.writeBytes_nextBlock hwrBytes
        have hcFk := Heaplet.compat_symm _ _ hc_kF
        have hFk_new : Heaplet.compat (Heaplet.op F hk) (Heaplet.ofBytesOnly b so.toInt.toNat [.byte newByte]) := by
          have := Heaplet.compat_symm _ _ hc_new_kF
          rwa [Heaplet.op_comm F hk hcFk]
        have ⟨hc_k_new, hc_F_knew⟩ := Heaplet.compat_assoc F hk _ hcFk hFk_new
        have hc_knew_F := Heaplet.compat_symm _ _ hc_F_knew
        have hholdsRet : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op hk (Heaplet.ofBytesOnly b so.toInt.toNat [.byte newByte])) F) := by
          have hknF := Heaplet.compat_assoc hk (Heaplet.ofBytesOnly b so.toInt.toNat [.byte newByte]) F hc_k_new hc_knew_F
          have heqH : Heaplet.op (Heaplet.op hk (Heaplet.ofBytesOnly b so.toInt.toNat [.byte newByte])) F =
              Heaplet.op (Heaplet.ofBytesOnly b so.toInt.toNat [.byte newByte]) (Heaplet.op hk F) := by
            rw [Heaplet.op_assoc hk _ F hc_k_new hc_knew_F,
                Heaplet.op_comm hk _ hknF.2,
                Heaplet.op_assoc _ F hk hknF.1 (Heaplet.compat_symm _ _ hknF.2),
                Heaplet.op_comm F hk hcFk]
          rwa [heqH]
        have hSl' : c99ByteSlice b so.toInt [some newByte] (Heaplet.ofBytesOnly b so.toInt.toNat [.byte newByte]) :=
          ⟨hoff, [.byte newByte], ⟨rfl, fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; rfl⟩, rfl⟩
        have hQ' := hCont _ hc_k_new hSl'
        have hstat' : Eval.StaticInitOk prog m' ∧ NoSig _ := ⟨fun bs hbs =>
          let ⟨bid, hro⟩ := hstat.1 bs hbs
          ⟨bid, hpresRo bid bs hro⟩, hstat.2⟩
        refine safeRetN_step ⟨_, StmtRel.store_ok hseAddr hseVal hcastSv hwrTyped⟩
          Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
        intro k hkStep s' hstep
        cases hstep with
        | store_ub hbad => exact False.elim (hbad ⟨b, so, ssub, sv, _, m', hseAddr, hseVal, hcastSv, hwrTyped⟩)
        | store_ok ha2 hv2 hc2 hwr2 =>
          rw [hseAddr] at ha2; cases ha2
          rw [hseVal] at hv2; cases hv2
          rw [hcastSv] at hc2; cases hc2
          rw [hwrTyped] at hwr2; cases hwr2
          exact hnorm k fr env _ m' os (Nat.le_of_lt hkStep) hfn hret hlt rfl rfl rfl rfl
            (by rw [hnbEq]; exact Nat.le_refl _) (by rw [hsdEq]; exact hdep) hstat' hag haddr hQ' hc_knew_F hholdsRet
      | void | bool _ | flt _ | ptr _ _ _ | fnPtr _ _ | null | undef | agg _ =>
        simp [toAbsVal] at htoSv'
    | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ =>
      simp [toAbsVal] at htoAddr
  wp_load_field := by
    intro prog fn dst base tag fld ty b off lo hi fl v v' Q R env
      hbase hfl hbit hoff hlo hhi hszLe hcast h ⟨⟨hvp, hrest1, hcvp, heq1, hVP, ⟨hpt, hrest2, hcpt, heq2, hPT, _⟩⟩, hQ⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddrEnv hcf hholds hnorm _
    subst heq1 heq2
    rcases hVP with ⟨bV, offV, loV, hiV, bmV, hpeq, _, _, _, hhiBmV, rfl⟩
    cases hpeq
    rcases hPT with ⟨hoffFl, hszPos, bmP, bs, hlenBs, hhiBmP, halMod, _, ⟨sv, hdec, htoSv⟩, rfl⟩
    change Heaplet.compat (Heaplet.ofBlkMeta b bmV) (Heaplet.op (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) hrest2) at hcvp
    change Heaplet.compat (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) hrest2 at hcpt
    change Heaplet.compat (Heaplet.op (Heaplet.ofBlkMeta b bmV) (Heaplet.op (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) hrest2)) F at hcf
    have ⟨hc_r1F, hc_vp_r1F⟩ := Heaplet.compat_assoc (Heaplet.ofBlkMeta b bmV) (Heaplet.op (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) hrest2) F hcvp hcf
    have hholdsVp : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBlkMeta b bmV) (Heaplet.op (Heaplet.op (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) hrest2) F)) := by
      change Heaplet.Holds globals m (Heaplet.op (Heaplet.op (Heaplet.ofBlkMeta b bmV) (Heaplet.op (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) hrest2)) F) at hholds
      rwa [← Heaplet.op_assoc _ _ F hcvp hcf]
    have ⟨blkV, hblkV, hbSzV, _, _, _⟩ := hholdsVp.2.2.2.2.1 b bmV (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofBlkMeta])
    have ⟨hc_r2F, hc_pt_r2F⟩ := Heaplet.compat_assoc (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) hrest2 F hcpt hc_r1F
    have hholdsPt : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) (Heaplet.op (Heaplet.ofBlkMeta b bmV) (Heaplet.op hrest2 F))) := by
      have hc_pt_vp : Heaplet.compat (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) (Heaplet.ofBlkMeta b bmV) := by
        have h2 := Heaplet.compat_symm _ _ hcvp
        rw [Heaplet.op_comm (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) hrest2 hcpt] at h2
        exact (Heaplet.compat_assoc hrest2 (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) (Heaplet.ofBlkMeta b bmV) (Heaplet.compat_symm _ _ hcpt) h2).1
      have hc_vp_pt_r2F : Heaplet.compat (Heaplet.ofBlkMeta b bmV) (Heaplet.op (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) (Heaplet.op hrest2 F)) := by
        rwa [Heaplet.op_assoc _ hrest2 F hcpt hc_r1F] at hc_vp_r1F
      have hc_ptvp_r2F : Heaplet.compat (Heaplet.op (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) (Heaplet.ofBlkMeta b bmV)) (Heaplet.op hrest2 F) := by
        have hsym := Heaplet.compat_symm _ _ hc_vp_pt_r2F
        have hcomm : Heaplet.compat (Heaplet.op (Heaplet.op hrest2 F) (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP)) (Heaplet.ofBlkMeta b bmV) := by
          rwa [Heaplet.op_comm (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) (Heaplet.op hrest2 F) hc_pt_r2F] at hsym
        have hres := (Heaplet.compat_assoc (Heaplet.op hrest2 F) (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) (Heaplet.ofBlkMeta b bmV)
          (Heaplet.compat_symm _ _ hc_pt_r2F) hcomm).2
        exact Heaplet.compat_symm _ _ hres
      have heqH : Heaplet.op (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) (Heaplet.op (Heaplet.ofBlkMeta b bmV) (Heaplet.op hrest2 F)) =
          Heaplet.op (Heaplet.ofBlkMeta b bmV) (Heaplet.op (Heaplet.op (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) hrest2) F) := by
        rw [← Heaplet.op_assoc _ (Heaplet.ofBlkMeta b bmV) (Heaplet.op hrest2 F) hc_pt_vp hc_ptvp_r2F,
            Heaplet.op_comm (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) (Heaplet.ofBlkMeta b bmV) hc_pt_vp,
            Heaplet.op_assoc (Heaplet.ofBlkMeta b bmV) (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) (Heaplet.op hrest2 F)
              (Heaplet.compat_symm _ _ hc_pt_vp) (by rwa [Heaplet.op_comm (Heaplet.ofBlkMeta b bmV) _ (Heaplet.compat_symm _ _ hc_pt_vp)]),
            ← Heaplet.op_assoc (Heaplet.ofBytes b (off + fl.offset).toNat bs bmP) hrest2 F hcpt hc_r1F]
      rwa [heqH]
    have hnewLoEq : (off + fl.offset).toNat = off.toNat + fl.offset := by omega
    have hhiSz : hi ≤ blkV.size := by omega
    obtain ⟨fSub, haddr, hfSubLo, hfSubHiGe, hfSubHiLe⟩ :=
      evalFieldAddr_sound hag hbase hfl hbit (by omega) hblkV hoff hlo hhi hhiSz
    have hhiSub : fSub.hi ≤ bmP.size := by
      have hmP := hholdsPt.2.2.2.2.1 b bmP (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofBytes])
      rcases hmP with ⟨blkP, hblkP, hbSzP, _, _, _⟩
      rw [hblkV] at hblkP; cases hblkP; omega
    rw [hnewLoEq] at hholdsPt halMod
    obtain ⟨blk, hblk, hbSz, _, _, hbBase, hrdBytes⟩ :=
      Heaplet.readBytes_ofBytes hholdsPt (sub := fSub) (by omega) (by rw [hlenBs]; omega) hhiSub
    have hoffLt : off.toNat + fl.offset < 2 ^ 63 := by
      have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
    have hal : Mem.isAligned blk (Int64.ofInt (off.toNat + fl.offset)) (alignofTy prog.tags ty.unqual) = true :=
      isAligned_of_nat hoffLt (alignofTy_pos prog.tags ty.unqual) (by rwa [hbBase])
    have hrdTyped : m.readTyped prog.tags b (Int64.ofInt (off.toNat + fl.offset)) fSub ty = some sv :=
      readTyped_of_decode hblk hszPos hal (by rwa [← hlenBs]) hdec
    obtain ⟨sv', hsc, hto'⟩ := castLocal_sound (locals := fr.locals) hlt htoSv hcast
    refine safeRetN_step ⟨_, StmtRel.load_ok haddr hrdTyped hsc⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | load_ub hbad => exact False.elim (hbad ⟨b, Int64.ofInt (off.toNat + fl.offset), fSub, sv, _, haddr, hrdTyped, hsc⟩)
    | load_ok ha2 hrd2 hset2 =>
      rw [haddr] at ha2; cases ha2
      rw [hrdTyped] at hrd2; cases hrd2
      rw [hsc] at hset2; cases hset2
      exact hnorm k { fr with locals := fr.locals.insert dst sv' } (env.update dst v') _ m os
        (Nat.le_of_lt hk) hfn hret hlt rfl rfl rfl rfl (Nat.le_refl _) hdep hstat
        (envAgree_update hag hto') (addrEnvAgree_update haddrEnv) hQ hcf hholds
  wp_store_field := by
    intro prog fn base tag fld ty val b off lo hi fl oldV? v v' Q R env
      hbase hval hcastV hnotF32 hnc hfl hbit _hflNc hoff hlo hhi hszLe
      h ⟨hpt, hk, hcpt, heq, hPT, ⟨⟨hvp, hkr, hcvp, heqK, hVP, _⟩, hCont⟩⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddrEnv hcf hholds hnorm _
    subst heq
    rcases hPT with ⟨hoffFl, hszPos, bm, oldBs, hlenOld, hhiBm, halMod, hpermRw, _, rfl⟩
    rcases hVP with ⟨bV, offV, loV, hiV, bmV, hpeq, _, _, _, hhiBmV, rfl⟩
    cases hpeq
    have hnewLoEq : (off + fl.offset).toNat = off.toNat + fl.offset := by omega
    rw [hnewLoEq] at hcpt hcf hholds hhiBm halMod
    have ⟨hc_kF, hc_pt_kF⟩ := Heaplet.compat_assoc (Heaplet.ofBytes b (off.toNat + fl.offset) oldBs bm) hk F hcpt hcf
    have hholds' : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytes b (off.toNat + fl.offset) oldBs bm) (Heaplet.op hk F)) := by
      rwa [← Heaplet.op_assoc _ hk F hcpt hcf]
    obtain ⟨sv, hseVal, htoVal⟩ := pureEval_sound (prog := prog)
      (addrLocals := fr.addrLocals) (globals := globals) (m := m) hag hval
    obtain ⟨sv', hcastSv, htoSv'⟩ := pureCast_sound htoVal hcastV
    obtain ⟨newBs, henc⟩ := evalCast_encodeVal prog.tags hszPos htoVal hcastSv
    have hlenNew : newBs.length = oldBs.length := (encodeVal_length prog.tags henc).trans hlenOld.symm
    have hdecNew : decodeVal ty newBs = some sv' := decodeVal_encodeVal henc (val_not_f32_of_abs htoSv' hnotF32)
    have ⟨blk, hblk, hbSz, _, hbPerm, hbBase, _⟩ := hholds'.2.2.2.2.1 b bm (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofBytes])
    have hhiSz : hi ≤ blk.size := by
      change hk = Heaplet.op (Heaplet.ofBlkMeta b bmV) hkr at heqK
      have hmAgree := hc_pt_kF.2.2.2.1 b
      rw [heqK] at hmAgree
      have h1 : (Heaplet.ofBytes b (off.toNat + fl.offset) oldBs bm).blkMeta b = some bm := by
        simp [Heaplet.ofBytes]
      have h2 : (Heaplet.op (Heaplet.op (Heaplet.ofBlkMeta b bmV) hkr) F).blkMeta b = some bmV := by
        simp [Heaplet.op, Heaplet.optOp, Heaplet.ofBlkMeta]
      rw [h1, h2] at hmAgree
      rcases hmAgree with hbot | hbot | heqBm
      · cases hbot
      · cases hbot
      · cases heqBm; omega
    obtain ⟨fSub, haddr, hfSubLo, hfSubHiGe, hfSubHiLe⟩ :=
      evalFieldAddr_sound hag hbase hfl hbit (by omega) hblk hoff hlo hhi hhiSz
    have hhiSub : fSub.hi ≤ bm.size := by omega
    obtain ⟨m', hwrBytes, hc_new_kF, hholdsNew, hsdEq, hpresRo⟩ :=
      Heaplet.writeBytes_ofBytes hc_pt_kF hholds' (hpermRw hnc).1 (hpermRw hnc).2 hlenNew (sub := fSub)
        (by omega) (by rw [hlenNew, hlenOld]; omega) hhiSub
    have hoffLt : off.toNat + fl.offset < 2 ^ 63 := by
      have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
    have hal : Mem.isAligned blk (Int64.ofInt (off.toNat + fl.offset)) (alignofTy prog.tags ty.unqual) = true :=
      isAligned_of_nat hoffLt (alignofTy_pos prog.tags ty.unqual) (by rwa [hbBase])
    have hwrTyped : m.writeTyped prog.tags b (Int64.ofInt (off.toNat + fl.offset)) fSub ty sv' = some m' :=
      writeTyped_of_encode hnc hblk hal henc hwrBytes
    have hcFk := Heaplet.compat_symm _ _ hc_kF
    have hFk_new : Heaplet.compat (Heaplet.op F hk) (Heaplet.ofBytes b (off.toNat + fl.offset) newBs bm) := by
      have := Heaplet.compat_symm _ _ hc_new_kF
      rwa [Heaplet.op_comm F hk hcFk]
    have ⟨hc_k_new, hc_F_knew⟩ := Heaplet.compat_assoc F hk _ hcFk hFk_new
    have hc_knew_F := Heaplet.compat_symm _ _ hc_F_knew
    have hholdsRet : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op hk (Heaplet.ofBytes b (off.toNat + fl.offset) newBs bm)) F) := by
      have hknF := Heaplet.compat_assoc hk (Heaplet.ofBytes b (off.toNat + fl.offset) newBs bm) F hc_k_new hc_knew_F
      have heqH : Heaplet.op (Heaplet.op hk (Heaplet.ofBytes b (off.toNat + fl.offset) newBs bm)) F =
          Heaplet.op (Heaplet.ofBytes b (off.toNat + fl.offset) newBs bm) (Heaplet.op hk F) := by
        rw [Heaplet.op_assoc hk _ F hc_k_new hc_knew_F,
            Heaplet.op_comm hk _ hknF.2,
            Heaplet.op_assoc _ F hk hknF.1 (Heaplet.compat_symm _ _ hknF.2),
            Heaplet.op_comm F hk hcFk]
      rwa [heqH]
    have hPT' : c99PointsTo prog.tags b (off + fl.offset) ty (some v')
        (Heaplet.ofBytes b (off.toNat + fl.offset) newBs bm) := by
      refine ⟨hoffFl, hszPos, bm, newBs, encodeVal_length prog.tags henc, ?_, ?_, hpermRw,
        ⟨sv', hdecNew, htoSv'⟩, by rw [hnewLoEq]⟩
      · rwa [hnewLoEq]
      · rwa [hnewLoEq]
    have hQ' := hCont _ hc_k_new hPT'
    have hstat' : Eval.StaticInitOk prog m' ∧ NoSig _ := ⟨fun bs hbs =>
      let ⟨bid, hro⟩ := hstat.1 bs hbs
      ⟨bid, hpresRo bid bs hro⟩, hstat.2⟩
    refine safeRetN_step ⟨_, StmtRel.store_ok haddr hseVal hcastSv hwrTyped⟩
      Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hkStep s' hstep
    cases hstep with
    | store_ub hbad =>
      exact False.elim (hbad ⟨b, Int64.ofInt (off.toNat + fl.offset), fSub, sv, sv', m', haddr, hseVal, hcastSv, hwrTyped⟩)
    | store_ok ha2 hv2 hc2 hwr2 =>
      rw [haddr] at ha2; cases ha2
      rw [hseVal] at hv2; cases hv2
      rw [hcastSv] at hc2; cases hc2
      rw [hwrTyped] at hwr2; cases hwr2
      exact hnorm k fr env _ m' os (Nat.le_of_lt hkStep) hfn hret hlt rfl rfl rfl rfl
        (by rw [Heaplet.writeBytes_nextBlock hwrBytes]; exact Nat.le_refl _) (by rw [hsdEq]; exact hdep) hstat' hag haddrEnv hQ' hc_knew_F hholdsRet
  wp_load_global := by
    intro prog fn dst sym gty ty v v' Q R env hcast h ⟨⟨hgp, hrest, hcgp, heq, hGP, _⟩, hQ⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddrEnv hcf hholds hnorm _
    subst heq
    rcases hGP with ⟨hszPos, b, bm, bs, hlenBs, hhiBm, halMod, _, ⟨sv, hdec, htoSv⟩, rfl⟩
    have hholds' : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofGlobalBytes sym b bs bm) (Heaplet.op hrest F)) := by
      rwa [← Heaplet.op_assoc _ hrest F hcgp hcf]
    obtain ⟨gty', blk, hgl, hblk, hbSz, _, _, hbBase, hrdBytes⟩ :=
      Heaplet.readBytes_ofGlobalBytes hholds' (by rw [hlenBs]; exact hhiBm)
    have hal : Mem.isAligned blk 0 (alignofTy prog.tags ty.unqual) = true :=
      isAligned_zero (alignofTy_pos prog.tags ty.unqual) (by rwa [hbBase])
    have hrdTyped : m.readTyped prog.tags b 0 (Mem.fullSubObj blk) ty = some sv :=
      readTyped_of_decode hblk hszPos hal (by rwa [← hlenBs]) hdec
    have haddr : Eval.evalExpr prog fr.locals fr.addrLocals globals m (.addrOfGlobal sym gty) =
        some (.ptr b 0 (Mem.fullSubObj blk)) := by
      simp [Eval.evalExpr, hgl, hblk]
    obtain ⟨sv', hsc, hto'⟩ := castLocal_sound (locals := fr.locals) hlt htoSv hcast
    refine safeRetN_step ⟨_, StmtRel.load_ok haddr hrdTyped hsc⟩ Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hk s' hstep
    cases hstep with
    | load_ub hbad => exact False.elim (hbad ⟨b, 0, Mem.fullSubObj blk, sv, _, haddr, hrdTyped, hsc⟩)
    | load_ok ha2 hrd2 hset2 =>
      rw [haddr] at ha2; cases ha2
      rw [hrdTyped] at hrd2; cases hrd2
      rw [hsc] at hset2; cases hset2
      exact hnorm k { fr with locals := fr.locals.insert dst sv' } (env.update dst v') _ m os
        (Nat.le_of_lt hk) hfn hret hlt rfl rfl rfl rfl (Nat.le_refl _) hdep hstat
        (envAgree_update hag hto') (addrEnvAgree_update haddrEnv) hQ hcf hholds
  wp_store_global := by
    intro prog fn sym gty ty val oldV? v v' Q R env hval hcastV hnotF32 hnc
      h ⟨hgp, hk, hcgp, heq, hGP, hCont⟩
      n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddrEnv hcf hholds hnorm _
    subst heq
    rcases hGP with ⟨hszPos, b, bm, oldBs, hlenOld, hhiBm, halMod, hpermRw, _, rfl⟩
    have ⟨hc_kF, hc_gp_kF⟩ := Heaplet.compat_assoc (Heaplet.ofGlobalBytes sym b oldBs bm) hk F hcgp hcf
    have hholds' : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofGlobalBytes sym b oldBs bm) (Heaplet.op hk F)) := by
      rwa [← Heaplet.op_assoc _ hk F hcgp hcf]
    obtain ⟨sv, hseVal, htoVal⟩ := pureEval_sound (prog := prog)
      (addrLocals := fr.addrLocals) (globals := globals) (m := m) hag hval
    obtain ⟨sv', hcastSv, htoSv'⟩ := pureCast_sound htoVal hcastV
    obtain ⟨newBs, henc⟩ := evalCast_encodeVal prog.tags hszPos htoVal hcastSv
    have hlenNew : newBs.length = oldBs.length := (encodeVal_length prog.tags henc).trans hlenOld.symm
    have hdecNew : decodeVal ty newBs = some sv' := decodeVal_encodeVal henc (val_not_f32_of_abs htoSv' hnotF32)
    have hbmRo : bm.roRanges = [] := (hpermRw hnc).2.trans (constFieldRanges_of_encodeVal prog.tags hnc henc)
    obtain ⟨gty', blk, m', hgl, hblk, _, _, _, hbBase, hwrBytes, hc_new_kF, hholdsNew, hsdEq, hpresRo⟩ :=
      Heaplet.writeBytes_ofGlobalBytes hc_gp_kF hholds' (hpermRw hnc).1 hbmRo hlenNew (by rw [hlenNew, hlenOld]; exact hhiBm)
    have hal : Mem.isAligned blk 0 (alignofTy prog.tags ty.unqual) = true :=
      isAligned_zero (alignofTy_pos prog.tags ty.unqual) (by rwa [hbBase])
    have hwrTyped : m.writeTyped prog.tags b 0 (Mem.fullSubObj blk) ty sv' = some m' :=
      writeTyped_of_encode hnc hblk hal henc hwrBytes
    have haddr : Eval.evalExpr prog fr.locals fr.addrLocals globals m (.addrOfGlobal sym gty) =
        some (.ptr b 0 (Mem.fullSubObj blk)) := by
      simp [Eval.evalExpr, hgl, hblk]
    have hcFk := Heaplet.compat_symm _ _ hc_kF
    have hFk_new : Heaplet.compat (Heaplet.op F hk) (Heaplet.ofGlobalBytes sym b newBs bm) := by
      have := Heaplet.compat_symm _ _ hc_new_kF
      rwa [Heaplet.op_comm F hk hcFk]
    have ⟨hc_k_new, hc_F_knew⟩ := Heaplet.compat_assoc F hk _ hcFk hFk_new
    have hc_knew_F := Heaplet.compat_symm _ _ hc_F_knew
    have hholdsRet : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op hk (Heaplet.ofGlobalBytes sym b newBs bm)) F) := by
      have hknF := Heaplet.compat_assoc hk (Heaplet.ofGlobalBytes sym b newBs bm) F hc_k_new hc_knew_F
      have heqH : Heaplet.op (Heaplet.op hk (Heaplet.ofGlobalBytes sym b newBs bm)) F =
          Heaplet.op (Heaplet.ofGlobalBytes sym b newBs bm) (Heaplet.op hk F) := by
        rw [Heaplet.op_assoc hk _ F hc_k_new hc_knew_F,
            Heaplet.op_comm hk _ hknF.2,
            Heaplet.op_assoc _ F hk hknF.1 (Heaplet.compat_symm _ _ hknF.2),
            Heaplet.op_comm F hk hcFk]
      rwa [heqH]
    have hGP' : c99GlobalPointsTo prog.tags sym ty (some v') (Heaplet.ofGlobalBytes sym b newBs bm) :=
      ⟨hszPos, b, bm, newBs, encodeVal_length prog.tags henc, hhiBm, halMod, hpermRw, ⟨sv', hdecNew, htoSv'⟩, rfl⟩
    have hQ' := hCont _ hc_k_new hGP'
    have hstat' : Eval.StaticInitOk prog m' ∧ NoSig _ := ⟨fun bs hbs =>
      let ⟨bid, hro⟩ := hstat.1 bs hbs
      ⟨bid, hpresRo bid bs hro⟩, hstat.2⟩
    refine safeRetN_step ⟨_, StmtRel.store_ok haddr hseVal hcastSv hwrTyped⟩
      Bool.false_ne_true (fun _ _ _ h => by cases h) ?_
    intro k hkStep s' hstep
    cases hstep with
    | store_ub hbad =>
      exact False.elim (hbad ⟨b, 0, Mem.fullSubObj blk, sv, sv', m', haddr, hseVal, hcastSv, hwrTyped⟩)
    | store_ok ha2 hv2 hc2 hwr2 =>
      rw [haddr] at ha2; cases ha2
      rw [hseVal] at hv2; cases hv2
      rw [hcastSv] at hc2; cases hc2
      rw [hwrTyped] at hwr2; cases hwr2
      exact hnorm k fr env _ m' os (Nat.le_of_lt hkStep) hfn hret hlt rfl rfl rfl rfl
        (by rw [Heaplet.writeBytes_nextBlock hwrBytes]; exact Nat.le_refl _) (by rw [hsdEq]; exact hdep) hstat' hag haddrEnv hQ' hc_knew_F hholdsRet
  fnValid_of_wp := by
    intro prog fn S hfind hSva hnotaken hptys hrty hwp
    refine ⟨fn, hfind, hSva, hnotaken, hptys, hrty, fun args hlen hcast h hpre => ?_⟩
    have h1 := hwp args hlen hcast h hpre
    intro n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds hnorm hretC
    exact h1 n F Phi fr rest globals m os hfn hret hlt hstk hdep hstat hag haddr hcf hholds
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfalse => False.elim hfalse) hretC
  fnValid_of_wp_void := by
    intro prog fn S hfind hvoid hSva hnotaken hptys hrty hwp
    refine ⟨fn, hfind, hSva, hnotaken, hptys, hrty, fun args hlen hcast h hpre => ?_⟩
    simpa [hvoid] using hwp args hlen hcast h hpre
  contract_of_wp := by
    intro prog fn c fuel hfind hnotaken hret hptys hscalar hwp globals
    refine ⟨fn, hfind, fun m os args hsig hstack hstat hglob hlen hty hpre => ?_⟩
    obtain ⟨aargs, hmapArgs, hlenA, hcastA⟩ := valHasCTy_list_toAbsVal hlen hscalar hty
    have hpush : m.pushFrame = some { m with stackDepth := m.stackDepth + 1 } := by
      simp only [Mem.pushFrame]
      have hlt : m.stackDepth < m.maxStackDepth := by omega
      simp [hlt]
    have hfnLen : args.length = fn.params.length := by
      have : (fn.params.map (·.2)).length = c.paramTys.length := congrArg List.length hptys
      simp at this; omega
    let m1 : Mem := { m with stackDepth := m.stackDepth + 1 }
    let fr : Frame := {
      fnSym := fn.sym
      retTy := fn.retTy
      localTys := Eval.localTyEnvOfList (fnLocalTys fn)
      locals := Eval.localEnvOfList ((fn.params.map (·.1)).zip args)
      addrLocals := {}
      stackBlks := []
      retDst? := none
      rest := []
    }
    refine ⟨.running fn.body [fr] globals m1 os, ?_, ?_⟩
    · simp [entryState, hpush, hfnLen, allocStackLocals_none_taken hnotaken, guard, Option.bind, pure, Pure.pure, fnLocalTys, m1, fr]
    · apply safe_and_post_of_forall_safeRetN (Phi := fun rv m' _ => interpSpecProp m' args (some rv) c.post)
      intro n
      have hbody := hwp aargs hlenA hcastA
      have hglob1 : Eval.GlobalInitOk prog globals m1 := globalInitOk_stackDepth hglob
      obtain ⟨hGlobs, _, hcGS, hcF, hholdsAll⟩ :=
        c99InitialGlobals_of_globalInitOk (prog := prog) (globals := globals) (m := m1) (fuel := fuel) (by simp [m1]; omega) hglob1
      have hsnapEq : Heaplet.ofStackSnapshot m1 = Heaplet.ofStackSnapshot m := rfl
      have hspec : c99SpecPred aargs none c.pre (Heaplet.ofStackSnapshot m1) := by
        rw [hsnapEq]; exact c99SpecPred_of_entry hmapArgs c.pre hpre
      have hcF_S : Heaplet.compat (Heaplet.ofStackFuel fuel) (Heaplet.ofStackSnapshot m1) :=
        compat_ofStackFuel_left fuel _
      have hcFS_G : Heaplet.compat (Heaplet.op (Heaplet.ofStackFuel fuel) (Heaplet.ofStackSnapshot m1)) hGlobs := by
        have hc_GS_F : Heaplet.compat (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m1)) (Heaplet.ofStackFuel fuel) :=
          Heaplet.compat_symm _ _ hcF
        exact Heaplet.compat_symm _ _ (Heaplet.compat_assoc hGlobs (Heaplet.ofStackSnapshot m1) (Heaplet.ofStackFuel fuel) hcGS hc_GS_F |> fun ⟨h2, h3⟩ => by
          rw [Heaplet.op_comm (Heaplet.ofStackSnapshot m1) (Heaplet.ofStackFuel fuel) h2] at h3; exact h3)
      have hholdsRepack : Heaplet.Holds globals m1
          (Heaplet.op (Heaplet.op (Heaplet.ofStackFuel fuel) (Heaplet.ofStackSnapshot m1)) hGlobs) := by
        have heqH : Heaplet.op (Heaplet.op (Heaplet.ofStackFuel fuel) (Heaplet.ofStackSnapshot m1)) hGlobs =
            Heaplet.op (Heaplet.ofStackFuel fuel) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m1)) := by
          rw [Heaplet.op_assoc (Heaplet.ofStackFuel fuel) (Heaplet.ofStackSnapshot m1) hGlobs hcF_S hcFS_G,
              Heaplet.op_comm (Heaplet.ofStackSnapshot m1) hGlobs (Heaplet.compat_symm _ _ hcGS)]
        rwa [heqH]
      have hpreComb : (@IProp.sep Heaplet _ (fun h => h = Heaplet.ofStackFuel fuel) (c99SpecPred aargs none c.pre))
          (Heaplet.op (Heaplet.ofStackFuel fuel) (Heaplet.ofStackSnapshot m1)) :=
        ⟨Heaplet.ofStackFuel fuel, Heaplet.ofStackSnapshot m1, hcF_S, rfl, rfl, hspec⟩
      have hag0 : EnvAgree (AbsEnv.ofFn (fun name => ((fn.params.map (·.1)).zip aargs).lookup name)) fr.locals :=
        envAgree_zip (by simp [hfnLen]) hmapArgs
      apply hbody _ hpreComb n hGlobs
        (fun rv m' _ => interpSpecProp m' args (some rv) c.post) fr [] globals m1 os
        ⟨rfl, rfl⟩ rfl (localTyEnvOfList_getElem? _) (fun _ hx => by cases hx) (by simp [m1]) (staticInitOk_pushFrame ⟨hstat, hsig⟩)
        hag0 (addrEnvAgree_ofFn _ {}) hcFS_G hholdsRepack
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfalse
        exact False.elim hfalse
      · intro _ rv av _ m' _ _ _ _ _ hto ⟨_, _, _, _, _, hpost⟩ _ _
        exact c99SpecPred_to_post hmapArgs hto c.post _ hpost
  contract_of_wp_globals := by
    intro prog fn c fuel hfind hnotaken hret hptys hscalar hwp globals
    refine ⟨fn, hfind, fun m os args hsig hstack hstat hglob hlen hty hpre => ?_⟩
    obtain ⟨aargs, hmapArgs, hlenA, hcastA⟩ := valHasCTy_list_toAbsVal hlen hscalar hty
    have hpush : m.pushFrame = some { m with stackDepth := m.stackDepth + 1 } := by
      simp only [Mem.pushFrame]
      have hlt : m.stackDepth < m.maxStackDepth := by omega
      simp [hlt]
    have hfnLen : args.length = fn.params.length := by
      have : (fn.params.map (·.2)).length = c.paramTys.length := congrArg List.length hptys
      simp at this; omega
    let m1 : Mem := { m with stackDepth := m.stackDepth + 1 }
    let fr : Frame := {
      fnSym := fn.sym
      retTy := fn.retTy
      localTys := Eval.localTyEnvOfList (fnLocalTys fn)
      locals := Eval.localEnvOfList ((fn.params.map (·.1)).zip args)
      addrLocals := {}
      stackBlks := []
      retDst? := none
      rest := []
    }
    refine ⟨.running fn.body [fr] globals m1 os, ?_, ?_⟩
    · simp [entryState, hpush, hfnLen, allocStackLocals_none_taken hnotaken, guard, Option.bind, pure, Pure.pure, fnLocalTys, m1, fr]
    · apply safe_and_post_of_forall_safeRetN (Phi := fun rv m' _ => interpSpecProp m' args (some rv) c.post)
      intro n
      have hbody := hwp aargs hlenA hcastA
      have hglob1 : Eval.GlobalInitOk prog globals m1 := globalInitOk_stackDepth hglob
      obtain ⟨hGlobs, hGProp, hcGS, hcF, hholdsAll⟩ :=
        c99InitialGlobals_of_globalInitOk (prog := prog) (globals := globals) (m := m1) (fuel := fuel) (by simp [m1]; omega) hglob1
      have hsnapEq : Heaplet.ofStackSnapshot m1 = Heaplet.ofStackSnapshot m := rfl
      have hspec : c99SpecPred aargs none c.pre (Heaplet.ofStackSnapshot m1) := by
        rw [hsnapEq]; exact c99SpecPred_of_entry hmapArgs c.pre hpre
      let hAll := Heaplet.op (Heaplet.ofStackFuel fuel) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m1))
      have hpreComb : (@IProp.sep Heaplet _ (fun h => h = Heaplet.ofStackFuel fuel)
            (@IProp.sep Heaplet _ (c99InitialGlobals prog) (c99SpecPred aargs none c.pre))) hAll :=
        ⟨Heaplet.ofStackFuel fuel, Heaplet.op hGlobs (Heaplet.ofStackSnapshot m1), hcF, rfl, rfl,
          ⟨hGlobs, Heaplet.ofStackSnapshot m1, hcGS, rfl, hGProp, hspec⟩⟩
      have hcAllEmp : Heaplet.compat hAll Heaplet.empty :=
        Heaplet.compat_symm _ _ (Heaplet.compat_emp_left hAll)
      have hholdsEmp : Heaplet.Holds globals m1 (Heaplet.op hAll Heaplet.empty) := by
        rw [Heaplet.op_comm hAll Heaplet.empty hcAllEmp, Heaplet.op_emp_left]
        exact hholdsAll
      have hag0 : EnvAgree (AbsEnv.ofFn (fun name => ((fn.params.map (·.1)).zip aargs).lookup name)) fr.locals :=
        envAgree_zip (by simp [hfnLen]) hmapArgs
      apply hbody hAll hpreComb n Heaplet.empty
        (fun rv m' _ => interpSpecProp m' args (some rv) c.post) fr [] globals m1 os
        ⟨rfl, rfl⟩ rfl (localTyEnvOfList_getElem? _) (fun _ hx => by cases hx) (by simp [m1]) (staticInitOk_pushFrame ⟨hstat, hsig⟩)
        hag0 (addrEnvAgree_ofFn _ {}) hcAllEmp hholdsEmp
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfalse
        exact False.elim hfalse
      · intro _ rv av _ m' _ _ _ _ _ hto ⟨_, _, _, _, _, hpost⟩ _ _
        exact c99SpecPred_to_post hmapArgs hto c.post _ hpost

/-- Adequacy Theorem: any project whose public contracts are verified strictly against
the opaque `Logic.Interface` satisfies concrete `Spec.ContractSafety`, the statement over the
executable semantics `Semantics.step` with external model `ext`. The logic is instantiated at
`extRel ext`, the outcomes `ext` produces under some oracle. -/
theorem adequacy (tus : List TranslationUnit) (contracts : List FnContract)
    (ext : ExtFn) {stackBudget : Nat}
    (h : AllContractsHold (c99Logic (extRel ext)) tus contracts stackBudget) :
    ContractSafety tus contracts ext stackBudget := by
  refine contractSafety_of_rel ?_
  intro globals c hc
  have hcHold := h c hc
  dsimp only [c99Logic] at hcHold
  exact hcHold globals

end Logic.Soundness
