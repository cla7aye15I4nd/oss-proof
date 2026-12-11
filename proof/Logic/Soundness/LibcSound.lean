import Logic.Interface.LibcAxioms
import Logic.Soundness.Adequacy
import Logic.Soundness.LibcRel

/-!
# Local Soundness of POSIX / libc Summaries (`Logic.Soundness.LibcSound`)

Proves `ExtValid` for each abstract libc/POSIX summary exported by
`Logic.Interface.LibcAxioms` against the relational view `LibcRel.ExtStep`, then transfers it to
the executable model `Libc.call` through `LibcRel.call_refines` (`transfer`).
-/

namespace Logic.Soundness

open Core Semantics Logic.Interface Logic.Interface.Libc
open LibcRel (readBytes_len_lt writeBytes_len_lt)

private theorem mapM_pair_inv {sargs : List Val} {a0 a1 : AbsVal}
    (h : sargs.mapM toAbsVal = some [a0, a1]) :
    ∃ v0 v1, sargs = [v0, v1] ∧ toAbsVal v0 = some a0 ∧ toAbsVal v1 = some a1 := by
  cases sargs with
  | nil => simp [List.mapM_nil] at h
  | cons v0 rest =>
    cases rest with
    | nil =>
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, pure, Pure.pure] at h
      cases hv0 : toAbsVal v0 <;> simp [hv0] at h
    | cons v1 rest2 =>
      cases rest2 with
      | nil =>
        simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, pure, Pure.pure] at h
        cases hv0 : toAbsVal v0 with
        | none => simp [hv0] at h
        | some x0 =>
          simp only [hv0] at h
          cases hv1 : toAbsVal v1 with
          | none => simp [hv1] at h
          | some x1 =>
            simp only [hv1, Option.some.injEq, List.cons.injEq, and_true] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨v0, v1, rfl, hv0, hv1⟩
      | cons v2 rest3 =>
        simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at h
        cases hv0 : toAbsVal v0 with
        | none => simp [hv0] at h
        | some _ =>
          simp only [hv0] at h
          cases hv1 : toAbsVal v1 with
          | none => simp [hv1] at h
          | some _ =>
            simp only [hv1] at h
            cases hv2 : toAbsVal v2 with
            | none => simp [hv2] at h
            | some _ =>
              simp only [hv2] at h
              cases hr : rest3.mapM toAbsVal <;> simp [hr] at h

private theorem toAbsVal_i32_inv {v : Val} {n : Int}
    (h : toAbsVal v = some (.int .i32 n)) :
    ∃ bv : BitVec 32, v = .int .i32 bv ∧ bv.toInt = n := by
  cases v with
  | int k bv =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.int.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨bv, rfl, rfl⟩
  | void | bool _ | flt _ | ptr _ _ _ | fnPtr _ _ | null | undef | agg _ =>
    simp [toAbsVal] at h

private theorem toAbsVal_ptr_inv {v : Val} {b : Nat} {off : Int} {lo hi : Nat}
    (h : toAbsVal v = some (.ptr b off lo hi)) :
    ∃ (o : Int64) (s : SubObj), v = .ptr b o s ∧ o.toInt = off ∧ s.lo = lo ∧ s.hi = hi := by
  cases v with
  | ptr b' o s =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨o, s, rfl, rfl, rfl, rfl⟩
  | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ =>
    simp [toAbsVal] at h

private theorem toAbsVal_fnPtr_inv {v : Val} {sym : SymRef} {sig : CTy}
    (h : toAbsVal v = some (.fnPtr sym sig)) :
    v = .fnPtr sym sig := by
  cases v with
  | fnPtr sym' sig' =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.fnPtr.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | void | bool _ | int _ _ | flt _ | ptr _ _ _ | null | undef | agg _ =>
    simp [toAbsVal] at h

private theorem bv_eq_of_toInt_eq {w : Nat} {a b : BitVec w} (h : a.toInt = b.toInt) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toInt] at h
  split at h <;> split at h <;> omega

private theorem int64_eq_zero_of_toInt {o : Int64} (h : o.toInt = 0) : o = 0 := by
  have hbv : o.toBitVec = (0 : Int64).toBitVec :=
    bv_eq_of_toInt_eq (by rw [← Int64.toInt, h]; rfl)
  exact Int64.toBitVec_inj.mp hbv

private theorem bv32_eq_one_of_toInt {bv : BitVec 32} (h : bv.toInt = 1) : bv = 1 :=
  bv_eq_of_toInt_eq (by simpa using h)

/-- Soundness of `fcntl(fd, F_GETFD)` (`F_GETFD == 1`). -/
theorem extValid_fcntl_getfd :
    (c99Logic LibcRel.ExtStep).ExtValid "fcntl" (fcntlGetfdSummary (c99Logic LibcRel.ExtStep)) := by
  refine ⟨by decide, c99SigTblKept_of_not_sig (by decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  rcases hpre with ⟨⟨fd, rfl⟩, rfl⟩
  obtain ⟨v0, v1, rfl, hv0, hv1⟩ := mapM_pair_inv hmap
  obtain ⟨fdBv, rfl, _⟩ := toAbsVal_i32_inv hv0
  obtain ⟨cmdBv, rfl, hcmd1⟩ := toAbsVal_i32_inv hv1
  have hcmdEq : cmdBv = 1 := bv32_eq_one_of_toInt hcmd1
  subst hcmdEq
  have hpreOk : LibcRel.ExtPre "fcntl" [.int .i32 fdBv, .int .i32 1] m os :=
    ⟨⟨.int .i32 0, m, os, .posixFd (LibcRel.PosixFdOk.fcntl_getfd_ok fdBv 0 m os (Or.inr (by decide)))⟩, trivial⟩
  refine ⟨⟨.ok (.int .i32 0) m os, hpreOk, .posixFd (LibcRel.PosixFdOk.fcntl_getfd_ok fdBv 0 m os (Or.inr (by decide)))⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
  | ok rv m' os' =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("fcntl" : String) = fn at hok
    generalize hargs : ([Val.int .i32 fdBv, Val.int .i32 1] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | memStr hm => cases hm <;> simp at hfn
    | posixFd hp =>
      cases hp <;> first | (simp at hfn; done) | (subst hfn; simp_all; done) | skip
      case fcntl_other hnot _ _ => exact False.elim (hnot fdBv rfl)
      case fcntl_getfd_ok fd' res hres =>
        let bv : BitVec 32 := BitVec.ofInt 32 res.toInt
        have hbvToInt : bv.toInt = res.toInt := by
          have hlo := Int32.le_toInt res
          have hhi := Int32.toInt_lt res
          dsimp only [bv]
          rw [BitVec.toInt_ofInt]
          change Int.bmod res.toInt (2 ^ 32 : Nat) = res.toInt
          exact Int.bmod_eq_of_le (by omega) (by omega)
        refine ⟨.int .i32 bv, .int .i32 bv.toInt,
          Heaplet.empty, m, os, rfl, rfl, ⟨⟨bv.toInt, rfl, ?_⟩, rfl⟩,
          hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩
        rw [hbvToInt]
        rcases hres with rfl | hge
        · exact Or.inl (by decide)
        · have hhi := Int32.toInt_lt res
          exact Or.inr ⟨hge, by simp [IntKind.maxVal, IntKind.signed, IntKind.bits]; omega⟩

/-- Soundness of 2-argument `open(path, flags)` on any static `.rodata` string literal
(with `O_CREAT` and `O_TMPFILE` clear so no 3rd `mode_t` argument is required). -/
theorem extValid_open_cstr :
    (c99Logic LibcRel.ExtStep).ExtValid "open" (openRoCStrSummary (c99Logic LibcRel.ExtStep)) := by
  refine ⟨by decide, c99SigTblKept_of_not_sig (by decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  rcases hpre with ⟨p, flags, bs, rfl, hnoCreat, hnoTmp, b, rfl, rfl⟩
  obtain ⟨v0, v1, rfl, hv0, hv1⟩ := mapM_pair_inv hmap
  obtain ⟨o, s, rfl, ho0, hslo, hshi⟩ := toAbsVal_ptr_inv hv0
  obtain ⟨flBv, rfl, hflToInt⟩ := toAbsVal_i32_inv hv1
  have hoEq : o = 0 := int64_eq_zero_of_toInt ho0
  subst hoEq
  have hflEq : BitVec.ofInt 32 flags = flBv := by
    apply bv_eq_of_toInt_eq
    have hlo := @BitVec.le_toInt 32 flBv
    have hhi := @BitVec.toInt_lt 32 flBv
    rw [← hflToInt, BitVec.toInt_ofInt]
    change Int.bmod flBv.toInt (2 ^ 32 : Nat) = flBv.toInt
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hnoMode : Libc.openNeedsMode flBv = false := by
    rw [← hflEq]
    simp only [Libc.openNeedsMode, Libc.linuxOCreat, Libc.linuxOTmpfile, hnoCreat, bne_self_eq_false,
      Bool.false_or, beq_eq_false_iff_ne, ne_eq, hnoTmp, not_false_eq_true]
  have hro : m.hasRoCStr b bs := hholds.2.2.2.1 b bs (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofRoStr])
  obtain ⟨blk, plen, hblk, hsz, hlen⟩ := strlenAt_of_hasRoCStr hro
  have hsEq : s = Mem.fullSubObj blk := by
    cases s
    simp only [Mem.fullSubObj]
    congr 1
    exact hshi.trans hsz.symm
  subst hsEq
  have hpreOk : LibcRel.ExtPre "open" [Val.ptr b 0 (Mem.fullSubObj blk), Val.int .i32 flBv] m os :=
    ⟨⟨.int .i32 (BitVec.ofInt 32 (-1 : Int32).toInt), m, os,
      .posixFd (LibcRel.PosixFdOk.open_ok b 0 (Mem.fullSubObj blk) plen flBv [] (-1) m os hlen (Or.inl rfl))⟩,
     fun hm => by rw [hnoMode] at hm; cases hm⟩
  refine ⟨⟨.ok (.int .i32 (BitVec.ofInt 32 (-1 : Int32).toInt)) m os, hpreOk,
    .posixFd (LibcRel.PosixFdOk.open_ok b 0 (Mem.fullSubObj blk) plen flBv [] (-1) m os hlen (Or.inl rfl))⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
  | ok rv m' os' =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("open" : String) = fn at hok
    generalize hargs : ([Val.ptr b 0 (Mem.fullSubObj blk), Val.int .i32 flBv] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | memStr hm => cases hm <;> simp at hfn
    | posixFd hp =>
      cases hp <;> first | (simp at hfn; done) | (subst hfn; simp_all; done) | skip
      case open_creat_fail =>
        cases hargs; simp_all
      case open_ok _ _ _ _ _ _ fd _ _ =>
        let bv : BitVec 32 := BitVec.ofInt 32 fd.toInt
        have hlo : IntKind.i32.minVal ≤ bv.toInt := by
          have := @BitVec.le_toInt 32 bv
          simp only [IntKind.minVal, IntKind.signed, IntKind.bits, ↓reduceIte]
          omega
        have hhi : bv.toInt ≤ IntKind.i32.maxVal := by
          have := @BitVec.toInt_lt 32 bv
          simp only [IntKind.maxVal, IntKind.signed, IntKind.bits, ↓reduceIte]
          omega
        exact ⟨.int .i32 bv, .int .i32 bv.toInt, Heaplet.ofRoStr b bs, m,
          (if fd == -1 then os else { os with openFds := fd :: os.openFds }),
          rfl, rfl,
          ⟨⟨bv.toInt, rfl, hlo, hhi⟩, ⟨.ptr b 0 0 (bs.length + 1), flags, bs, rfl, b, rfl, rfl⟩⟩,
          hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro' => hro', by split <;> rfl⟩

/-- Soundness of `signal(signum, SIG_IGN)`. -/
theorem extValid_signal_ign :
    (c99Logic LibcRel.ExtStep).ExtValid "signal" (signalIgnSummary (c99Logic LibcRel.ExtStep)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro _ sargs aargs h m os rv m' os' hmap hpre hout hempty
    rcases hpre with ⟨⟨signum, sig, rfl, hsig⟩, rfl⟩
    obtain ⟨v0, v1, rfl, hv0, hv1⟩ := mapM_pair_inv hmap
    obtain ⟨sigBv, rfl, _⟩ := toAbsVal_i32_inv hv0
    have hv1Eq : v1 = .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig := toAbsVal_fnPtr_inv hv1
    subst hv1Eq
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("signal" : String) = fn at hok
    generalize hargs : ([Val.int .i32 sigBv, Val.fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | memStr hm => cases hm <;> simp at hfn
    | posixFd hp =>
      cases hp <;> first | (simp at hfn; done) | (subst hfn; simp_all; done) | skip
      case signal_other hnot _ _ => exact False.elim (hnot sigBv sig hargs.symm)
      case signal_ign_ok => simp [Libc.setSigHandler, hempty]
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  rcases hpre with ⟨⟨signum, sig, rfl, hsig⟩, rfl⟩
  obtain ⟨v0, v1, rfl, hv0, hv1⟩ := mapM_pair_inv hmap
  obtain ⟨sigBv, rfl, _⟩ := toAbsVal_i32_inv hv0
  have hv1Eq : v1 = .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig := toAbsVal_fnPtr_inv hv1
  subst hv1Eq
  have hpreOk : LibcRel.ExtPre "signal" [.int .i32 sigBv, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] m os :=
    ⟨⟨.null, m, _, .posixFd (LibcRel.PosixFdOk.signal_ign_ok sigBv sig .null m os hsig (Or.inl rfl))⟩, trivial⟩
  refine ⟨⟨.ok .null m _, hpreOk, .posixFd (LibcRel.PosixFdOk.signal_ign_ok sigBv sig .null m os hsig (Or.inl rfl))⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
  | ok rv m' os' =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("signal" : String) = fn at hok
    generalize hargs : ([Val.int .i32 sigBv, Val.fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | memStr hm => cases hm <;> simp at hfn
    | posixFd hp =>
      cases hp <;> first | (simp at hfn; done) | (subst hfn; simp_all; done) | skip
      case signal_other hnot _ _ => exact False.elim (hnot sigBv sig hargs.symm)
      case signal_ign_ok _ sig' hsig' hret =>
        rcases hret with rfl | ⟨sym', rfl⟩
        · exact ⟨.null, .null, Heaplet.empty, m, _, rfl, rfl, ⟨Or.inl rfl, rfl⟩,
            hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩
        · exact ⟨.fnPtr sym' sig', .fnPtr sym' sig',
            Heaplet.empty, m, _, rfl, rfl, ⟨Or.inr ⟨sym', sig', rfl, hsig'⟩, rfl⟩,
            hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩

/-- C23 §7.24.3.5p3: `realloc(non-null, 0)` violates `LibcRel.ExtPre` (is strictly UB).
Kernel-checked guard preventing any `ExtOk` constructor (including `BitVec.ofNat` wraparound)
from allowing glibc-unsound `realloc(p, 0)` to return `NULL` with `p` still live. -/
theorem realloc_nonnull_zero_not_extPre (b : BlockId) (off : Int64) (sub : SubObj)
    (m : Mem) (os : OSState) :
    ¬ LibcRel.ExtPre "realloc" [.ptr b off sub, .int .u64 0] m os := by
  rintro ⟨⟨rv, m', os', hok⟩, _⟩
  generalize hfn : ("realloc" : String) = fn at hok
  generalize hargs : ([Val.ptr b off sub, Val.int .u64 0] : List Val) = args at hok
  cases hok with
  | memStr hm => cases hm <;> simp at hfn
  | posixFd hp => cases hp <;> simp at hfn
  | alloc ha =>
    cases ha <;> first | (simp at hfn; done) | skip
    case realloc_null_ok => simp at hargs
    case realloc_oom n hpos _ _ =>
      injection hargs with _ htl
      injection htl with hv
      injection hv with _ hbv
      exact hpos hbv.symm
    case realloc_ok _ _ _ n hpos hsz _ _ _ _ _ _ _ _ _ =>
      injection hargs with _ htl
      injection htl with hv
      injection hv with _ hbv
      have h0 : (BitVec.ofNat 64 n).toNat = 0 := by
        rw [← hbv]; rfl
      simp only [BitVec.toNat_ofNat] at h0
      have hlim : ptrDiffLimit = 2 ^ 63 := rfl
      omega

/-! ## General C11 Allocator & Memory/String Soundness Proofs -/

private theorem mapM_singleton_inv {sargs : List Val} {a0 : AbsVal}
    (h : sargs.mapM toAbsVal = some [a0]) :
    ∃ v0, sargs = [v0] ∧ toAbsVal v0 = some a0 := by
  cases sargs with
  | nil => simp [List.mapM_nil] at h
  | cons v0 rest =>
    cases rest with
    | nil =>
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, pure, Pure.pure] at h
      cases hv0 : toAbsVal v0 with
      | none => simp [hv0] at h
      | some x0 =>
        simp only [hv0, Option.some.injEq, List.cons.injEq, and_true] at h
        subst h; exact ⟨v0, rfl, hv0⟩
    | cons v1 rest2 =>
      simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at h
      cases hv0 : toAbsVal v0 <;> simp [hv0] at h
      cases hv1 : toAbsVal v1 <;> simp [hv1] at h
      cases hr : rest2.mapM toAbsVal <;> simp [hr] at h

private theorem mapM_triple_inv {sargs : List Val} {a0 a1 a2 : AbsVal}
    (h : sargs.mapM toAbsVal = some [a0, a1, a2]) :
    ∃ v0 v1 v2, sargs = [v0, v1, v2] ∧
      toAbsVal v0 = some a0 ∧ toAbsVal v1 = some a1 ∧ toAbsVal v2 = some a2 := by
  cases sargs with
  | nil => simp [List.mapM_nil] at h
  | cons v0 rest =>
    simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at h
    cases hv0 : toAbsVal v0 with
    | none => simp [hv0] at h
    | some x0 =>
      simp only [hv0] at h
      cases hrest : rest.mapM toAbsVal with
      | none => simp [hrest] at h
      | some xs =>
        simp only [hrest, Option.some.injEq, List.cons.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨v1, v2, rfl, hv1, hv2⟩ := mapM_pair_inv hrest
        exact ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩

private theorem toAbsVal_u64_inv {v : Val} {n : Int}
    (h : toAbsVal v = some (.int .u64 n)) :
    ∃ bv : BitVec 64, v = .int .u64 bv ∧ (bv.toNat : Int) = n := by
  cases v with
  | int k bv =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.int.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨bv, rfl, rfl⟩
  | void | bool _ | flt _ | ptr _ _ _ | fnPtr _ _ | null | undef | agg _ =>
    simp [toAbsVal] at h

private theorem toAbsVal_null_inv {v : Val} (h : toAbsVal v = some .null) : v = .null := by
  cases v <;> simp [toAbsVal] at h
  rfl

private theorem bv64_eq_ofNat {bv : BitVec 64} {n : Nat}
    (hlt : n < 2 ^ 64) (heq : (bv.toNat : Int) = (n : Int)) :
    bv = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem nat_eq_of_bv64_eq {n m : Nat} (hn : n < 2 ^ 63) (hm : m < 2 ^ 63)
    (heq : BitVec.ofNat 64 n = BitVec.ofNat 64 m) : n = m := by
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact h

private theorem int64_eq_ofInt_toNat' {o : Int64} (h : 0 ≤ o.toInt) :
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

private theorem disjointRanges_of_compat_ofBytesOnly {bd bs : BlockId} {od os_ : Int64}
    {dstRaw srcRaw : List MemByte} {n : Nat}
    (hc : Heaplet.compat (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw)
                         (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw))
    (hod : 0 ≤ od.toInt) (hos : 0 ≤ os_.toInt)
    (hdLen : dstRaw.length = n) (hsLen : srcRaw.length = n) :
    Libc.disjointRanges bd od bs os_ n = true := by
  unfold Libc.disjointRanges
  by_cases hbd : bd = bs
  · subst hbd
    by_cases h1 : od.toInt + n ≤ os_.toInt
    · simp [h1]
    · by_cases h2 : os_.toInt + n ≤ od.toInt
      · simp [h2]
      · exfalso
        have hpos : 0 < n := by omega
        let k := max od.toInt.toNat os_.toInt.toNat
        have hk1 : od.toInt.toNat ≤ k ∧ k < od.toInt.toNat + dstRaw.length := by
          dsimp only [k]; omega
        have hk2 : os_.toInt.toNat ≤ k ∧ k < os_.toInt.toNat + srcRaw.length := by
          dsimp only [k]; omega
        rcases hc.1 (bd, k) with hL | hR
        · have hi : k - od.toInt.toNat < dstRaw.length := by omega
          dsimp only [Heaplet.ofBytesOnly] at hL
          simp only [beq_self_eq_true, hk1.1, hk1.2, and_self, ↓reduceIte,
            List.getElem?_eq_getElem hi] at hL
          cases hL
        · have hi : k - os_.toInt.toNat < srcRaw.length := by omega
          dsimp only [Heaplet.ofBytesOnly] at hR
          simp only [beq_self_eq_true, hk2.1, hk2.2, and_self, ↓reduceIte,
            List.getElem?_eq_getElem hi] at hR
          cases hR
  · have hne : (bd != bs) = true := bne_iff_ne.mpr hbd
    simp [hne]

/-- Soundness of C11 `malloc(n)`. -/
theorem extValid_malloc :
    (c99Logic LibcRel.ExtStep).ExtValid "malloc" (mallocSummary (c99Logic LibcRel.ExtStep)) := by
  refine ⟨by decide, c99SigTblKept_of_not_sig (by decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  rcases hpre with ⟨⟨n, rfl, hnLt⟩, rfl⟩
  obtain ⟨v0, rfl, hv0⟩ := mapM_singleton_inv hmap
  obtain ⟨bv, rfl, hbv⟩ := toAbsVal_u64_inv hv0
  have hbvEq : bv = BitVec.ofNat 64 n := bv64_eq_ofNat (by omega) hbv
  subst hbvEq
  have hpreOk : LibcRel.ExtPre "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os :=
    ⟨⟨.null, m, os, .alloc (.malloc_null n m os)⟩, trivial⟩
  refine ⟨⟨.ok .null m os, hpreOk, .alloc (.malloc_null n m os)⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
  | ok rv m' os' =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("malloc" : String) = fn at hok
    generalize hargs : ([Val.int .u64 (BitVec.ofNat 64 n)] : List Val) = args at hok
    cases hok with
    | memStr hm => cases hm <;> simp at hfn
    | posixFd hp => cases hp <;> simp at hfn
    | alloc ha =>
      cases ha <;> first | (simp at hfn; done) | skip
      case malloc_null =>
        exact ⟨.null, .null, Heaplet.empty, m, os, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
          hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩
      case malloc_ok =>
        rename_i n' hsz' base hpos' hba bid hdisj' halloc
        injection hargs with hv _
        injection hv with _ hbvEq'
        have hnEq : n' = n := nat_eq_of_bv64_eq hsz' hnLt hbvEq'.symm
        subst hnEq
        have hholdsF : Heaplet.Holds globals m F := by
          change Heaplet.Holds globals m (Heaplet.op Heaplet.empty F) at hholds
          rwa [Heaplet.op_emp_left] at hholds
        obtain ⟨hcAB, hcAllF, hholdsNew, hsd, hpresRo⟩ := Heaplet.holds_alloc_block hholdsF halloc
        have hnextLe : m.nextBlock ≤ m'.nextBlock := by
          simp only [Mem.alloc, Mem.allocArr, Prod.mk.injEq] at halloc
          rcases halloc with ⟨_, rfl⟩
          simp [Mem.nextBlock]
        refine ⟨.ptr bid 0 ⟨0, n', Nat.zero_le _⟩, .ptr bid 0 0 n',
          Heaplet.op (Heaplet.ofAllocBlk bid .libcHeap ⟨n', 16, .rw, base, []⟩)
            (Heaplet.ofBytesOnly bid 0 ((List.range n').map fun _ => .undef)),
          m', os, rfl, rfl, Or.inr ⟨bid, by simp, ?_⟩, hcAllF, hholdsNew, hsd, hnextLe, hpresRo, rfl⟩
        refine ⟨Heaplet.ofAllocBlk bid .libcHeap ⟨n', 16, .rw, base, []⟩,
          Heaplet.ofBytesOnly bid 0 ((List.range n').map fun _ => .undef), hcAB, rfl,
          ⟨⟨n', 16, .rw, base, []⟩, rfl, rfl, rfl, Nat.zero_lt_succ 15, fun _ => ⟨rfl, hba⟩, rfl⟩,
          ⟨by omega, (List.range n').map fun _ => .undef, ⟨by simp, fun i hi => by simp⟩, rfl⟩⟩

/-- Soundness of C11 `calloc(k, n)`. -/
theorem extValid_calloc :
    (c99Logic LibcRel.ExtStep).ExtValid "calloc" (callocSummary (c99Logic LibcRel.ExtStep)) := by
  refine ⟨by decide, c99SigTblKept_of_not_sig (by decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  rcases hpre with ⟨⟨k, n, rfl, hknLt⟩, rfl⟩
  obtain ⟨v0, v1, rfl, hv0, hv1⟩ := mapM_pair_inv hmap
  obtain ⟨bvk, rfl, hbvk⟩ := toAbsVal_u64_inv hv0
  obtain ⟨bvn, rfl, hbvn⟩ := toAbsVal_u64_inv hv1
  have hkLt64 : k < 2 ^ 64 := by have := bvk.isLt; omega
  have hnLt64 : n < 2 ^ 64 := by have := bvn.isLt; omega
  have hbvkEq : bvk = BitVec.ofNat 64 k := bv64_eq_ofNat hkLt64 hbvk
  have hbvnEq : bvn = BitVec.ofNat 64 n := bv64_eq_ofNat hnLt64 hbvn
  subst hbvkEq hbvnEq
  have hpreOk : LibcRel.ExtPre "calloc" [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] m os :=
    ⟨⟨.null, m, os, .alloc (.calloc_null k n m os)⟩, trivial⟩
  refine ⟨⟨.ok .null m os, hpreOk, .alloc (.calloc_null k n m os)⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
  | ok rv m' os' =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("calloc" : String) = fn at hok
    generalize hargs : ([Val.int .u64 (BitVec.ofNat 64 k), Val.int .u64 (BitVec.ofNat 64 n)] : List Val) = args at hok
    cases hok with
    | memStr hm => cases hm <;> simp at hfn
    | posixFd hp => cases hp <;> simp at hfn
    | alloc ha =>
      cases ha <;> first | (simp at hfn; done) | skip
      case calloc_null =>
        exact ⟨.null, .null, Heaplet.empty, m, os, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
          hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩
      case calloc_ok =>
        rename_i k' n' hsz' base hpos' hba bid hdisj' halloc
        injection hargs with hv0' htl
        injection htl with hv1' _
        injection hv0' with _ hbk'
        injection hv1' with _ hbn'
        have hkMod : k' % 2 ^ 64 = k := by
          have := congrArg BitVec.toNat hbk'
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64] at this; exact this.symm
        have hnMod : n' % 2 ^ 64 = n := by
          have := congrArg BitVec.toNat hbn'
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at this; exact this.symm
        have htotEq : k' * n' = k * n := by
          by_cases hk0 : k' = 0
          · subst hk0; simp at hkMod; subst hkMod; simp
          · by_cases hn0 : n' = 0
            · subst hn0; simp at hnMod; subst hnMod; simp
            · have hkLe : k' ≤ k' * n' := Nat.le_mul_of_pos_right k' (Nat.pos_of_ne_zero hn0)
              have hnLe : n' ≤ k' * n' := Nat.le_mul_of_pos_left n' (Nat.pos_of_ne_zero hk0)
              have hlim : ptrDiffLimit = 2 ^ 63 := rfl
              have hk'Eq : k' = k := by rw [← hkMod, Nat.mod_eq_of_lt (by omega)]
              have hn'Eq : n' = n := by rw [← hnMod, Nat.mod_eq_of_lt (by omega)]
              rw [hk'Eq, hn'Eq]
        have hholdsF : Heaplet.Holds globals m F := by
          change Heaplet.Holds globals m (Heaplet.op Heaplet.empty F) at hholds
          rwa [Heaplet.op_emp_left] at hholds
        obtain ⟨hcAB, hcAllF, hholdsNew, hsd, hpresRo⟩ := Heaplet.holds_alloc_block hholdsF halloc
        have hnextLe : m.nextBlock ≤ m'.nextBlock := by
          simp only [Mem.alloc, Mem.allocArr, Prod.mk.injEq] at halloc
          rcases halloc with ⟨_, rfl⟩
          simp [Mem.nextBlock]
        refine ⟨.ptr bid 0 ⟨0, k' * n', Nat.zero_le _⟩, .ptr bid 0 0 (k' * n'),
          Heaplet.op (Heaplet.ofAllocBlk bid .libcHeap ⟨k' * n', 16, .rw, base, []⟩)
            (Heaplet.ofBytesOnly bid 0 ((List.range (k' * n')).map fun _ => .byte 0)),
          m', os, rfl, rfl, Or.inr ⟨bid, by simp [htotEq], ?_⟩, hcAllF, hholdsNew, hsd, hnextLe, hpresRo, rfl⟩
        dsimp only [c99Logic]
        rw [Int.toNat_natCast, Int.toNat_natCast, ← htotEq]
        refine ⟨Heaplet.ofAllocBlk bid .libcHeap ⟨k' * n', 16, .rw, base, []⟩,
          Heaplet.ofBytesOnly bid 0 ((List.range (k' * n')).map fun _ => .byte 0), hcAB, rfl,
          ⟨⟨k' * n', 16, .rw, base, []⟩, rfl, rfl, rfl, Nat.zero_lt_succ 15, fun _ => ⟨rfl, hba⟩, rfl⟩,
          ⟨by omega, (List.range (k' * n')).map fun _ => .byte 0,
           ⟨by simp, fun i hi => by
             simp only [List.length_replicate] at hi
             simp [hi]⟩, rfl⟩⟩

/-- Soundness of C11 `free(p)`. -/
theorem extValid_free (sz : Nat) (bs : List (Option UInt8)) :
    (c99Logic LibcRel.ExtStep).ExtValid "free" (freeSummary (c99Logic LibcRel.ExtStep) sz bs) := by
  refine ⟨by decide, c99SigTblKept_of_not_sig (by decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  rcases hpre with ⟨rfl, rfl⟩ | ⟨b, lo, hi, rfl, hbsLen, h1, h2, hc12, heq, ⟨bm, hbmSz, _, _, _, _, rfl⟩, ⟨_, raw, ⟨hrLen, _⟩, h2Eq⟩⟩
  · obtain ⟨v0, rfl, hv0⟩ := mapM_singleton_inv hmap
    have hv0Eq : v0 = .null := toAbsVal_null_inv hv0
    subst hv0Eq
    have hpreOk : LibcRel.ExtPre "free" [.null] m os :=
      ⟨⟨.void, m, os, .alloc (.free_null m os)⟩, trivial⟩
    refine ⟨⟨.ok .void m os, hpreOk, .alloc (.free_null m os)⟩, ?_⟩
    intro out hout
    cases out with
    | ub => exact False.elim (hout hpreOk)
    | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
    | ok rv m' os' =>
      rcases hout with ⟨_, hok⟩
      generalize hfn : ("free" : String) = fn at hok
      generalize hargs : ([Val.null] : List Val) = args at hok
      cases hok with
      | memStr hm => cases hm <;> simp at hfn
      | posixFd hp => cases hp <;> simp at hfn
      | alloc ha =>
        cases ha <;> first | (simp at hfn; done) | (simp at hargs; done) | skip
        exact ⟨.void, .void, Heaplet.empty, m, os, rfl, rfl, ⟨rfl, rfl⟩,
          hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩
  · obtain ⟨v0, rfl, hv0⟩ := mapM_singleton_inv hmap
    obtain ⟨o, sub, rfl, ho0, _, _⟩ := toAbsVal_ptr_inv hv0
    have hoEq : o = 0 := int64_eq_zero_of_toInt ho0
    subst hoEq
    change h2 = Heaplet.ofBytesOnly b 0 raw at h2Eq
    change h = Heaplet.op (Heaplet.ofAllocBlk b .libcHeap bm) h2 at heq
    subst h2Eq heq
    obtain ⟨blk, _, _, _, hfree, hholdsDrop, hsdDrop, hpresRo⟩ :=
      Heaplet.holds_dropBlock (by omega : raw.length = bm.size) hcf hholds
    have hpreOk : LibcRel.ExtPre "free" [.ptr b 0 sub] m os :=
      ⟨⟨.void, m.dropBlock b, os, .alloc (.free_ok b sub m (m.dropBlock b) os hfree)⟩, trivial⟩
    refine ⟨⟨.ok .void (m.dropBlock b) os, hpreOk, .alloc (.free_ok b sub m (m.dropBlock b) os hfree)⟩, ?_⟩
    intro out hout
    cases out with
    | ub => exact False.elim (hout hpreOk)
    | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
    | ok rv m' os' =>
      rcases hout with ⟨_, hok⟩
      generalize hfn : ("free" : String) = fn at hok
      generalize hargs : ([Val.ptr b 0 sub] : List Val) = args at hok
      cases hok with
      | memStr hm => cases hm <;> simp at hfn
      | posixFd hp => cases hp <;> simp at hfn
      | alloc ha =>
        cases ha <;> first | (simp at hfn; done) | (simp at hargs; done) | skip
        case free_ok b' sub' m' hfree' =>
          injection hargs with hv _
          injection hv with hbEq _ _
          subst hbEq
          rw [hfree] at hfree'; cases hfree'
          exact ⟨.void, .void, Heaplet.empty, m.dropBlock b, os, rfl, rfl, ⟨rfl, rfl⟩,
            Heaplet.compat_emp_left F, by rwa [Heaplet.op_emp_left], hsdDrop, by simp [Mem.dropBlock, Mem.nextBlock], hpresRo, rfl⟩

/-- Soundness of C11/C23 `realloc(p, n)`. -/
theorem extValid_realloc (oldSz : Nat) (oldBs : List (Option UInt8)) :
    (c99Logic LibcRel.ExtStep).ExtValid "realloc" (reallocSummary (c99Logic LibcRel.ExtStep) oldSz oldBs) := by
  refine ⟨by decide, c99SigTblKept_of_not_sig (by decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  rcases hpre with ⟨n, rfl, hnLt, rfl⟩ | ⟨b, lo, hi, n, rfl, hnPos, hnLt, holdLen, h1, h2, hc12, heq, ⟨bm, hbmSz, hbmRw, hbmRo, hbmAl, hbmHeap, rfl⟩, ⟨_, raw, ⟨hrLen, hrMatch⟩, h2Eq⟩⟩
  · -- Case `p = NULL`
    obtain ⟨v0, v1, rfl, hv0, hv1⟩ := mapM_pair_inv hmap
    have hv0Eq : v0 = .null := toAbsVal_null_inv hv0
    subst hv0Eq
    obtain ⟨bv, rfl, hbv⟩ := toAbsVal_u64_inv hv1
    have hbvEq : bv = BitVec.ofNat 64 n := bv64_eq_ofNat (by omega) hbv
    subst hbvEq
    have hpreOk : LibcRel.ExtPre "realloc" [.null, .int .u64 (BitVec.ofNat 64 n)] m os :=
      ⟨⟨.null, m, os, .alloc (.realloc_null_ok n .null m m os os (.malloc_null n m os))⟩, trivial⟩
    refine ⟨⟨.ok .null m os, hpreOk, .alloc (.realloc_null_ok n .null m m os os (.malloc_null n m os))⟩, ?_⟩
    intro out hout
    cases out with
    | ub => exact False.elim (hout hpreOk)
    | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
    | ok rv m' os' =>
      rcases hout with ⟨_, hok⟩
      generalize hfn : ("realloc" : String) = fn at hok
      generalize hargs : ([Val.null, Val.int .u64 (BitVec.ofNat 64 n)] : List Val) = args at hok
      cases hok with
      | memStr hm => cases hm <;> simp at hfn
      | posixFd hp => cases hp <;> simp at hfn
      | alloc ha =>
        cases ha <;> first | (simp at hfn; done) | (simp at hargs; done) | skip
        case realloc_null_ok =>
          rename_i n' hm
          injection hargs with _ htl
          injection htl with hv _
          injection hv with _ hbv'
          generalize hfnM : ("malloc" : String) = fnM at hm
          generalize hargsM : ([Val.int .u64 (BitVec.ofNat 64 n')] : List Val) = argsM at hm
          cases hm <;> first | (simp at hfnM; done) | skip
          case malloc_null =>
            exact ⟨.null, .null, Heaplet.empty, m, os, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
              hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩
          case malloc_ok =>
            rename_i n'' hsz'' base hpos'' hba bid hdisj'' halloc
            injection hargsM with hvM _
            injection hvM with _ hbvM
            have hnEq : n'' = n := nat_eq_of_bv64_eq hsz'' hnLt (hbvM.symm.trans hbv'.symm)
            subst hnEq
            have hholdsF : Heaplet.Holds globals m F := by
              change Heaplet.Holds globals m (Heaplet.op Heaplet.empty F) at hholds
              rwa [Heaplet.op_emp_left] at hholds
            obtain ⟨hcAB, hcAllF, hholdsNew, hsd, hpresRo⟩ := Heaplet.holds_alloc_block hholdsF halloc
            have hnextLe : m.nextBlock ≤ m'.nextBlock := by
              simp only [Mem.alloc, Mem.allocArr, Prod.mk.injEq] at halloc
              rcases halloc with ⟨_, rfl⟩
              simp [Mem.nextBlock]
            refine ⟨.ptr bid 0 ⟨0, n'', Nat.zero_le _⟩, .ptr bid 0 0 n'',
              Heaplet.op (Heaplet.ofAllocBlk bid .libcHeap ⟨n'', 16, .rw, base, []⟩)
                (Heaplet.ofBytesOnly bid 0 ((List.range n'').map fun _ => .undef)),
              m', os, rfl, rfl, Or.inr ⟨bid, by simp, ?_⟩, hcAllF, hholdsNew, hsd, hnextLe, hpresRo, rfl⟩
            refine ⟨Heaplet.ofAllocBlk bid .libcHeap ⟨n'', 16, .rw, base, []⟩,
              Heaplet.ofBytesOnly bid 0 ((List.range n'').map fun _ => .undef), hcAB, rfl,
              ⟨⟨n'', 16, .rw, base, []⟩, rfl, rfl, rfl, Nat.zero_lt_succ 15, fun _ => ⟨rfl, hba⟩, rfl⟩,
              ⟨by omega, (List.range n'').map fun _ => .undef, ⟨by simp, fun i hi => by simp⟩, rfl⟩⟩
  · -- Case `p = .ptr b 0 lo hi`, `0 < n < 2^63`
    obtain ⟨v0, v1, rfl, hv0, hv1⟩ := mapM_pair_inv hmap
    obtain ⟨o, sub, rfl, ho0, _, _⟩ := toAbsVal_ptr_inv hv0
    have hoEq : o = 0 := int64_eq_zero_of_toInt ho0
    subst hoEq
    obtain ⟨bv, rfl, hbv⟩ := toAbsVal_u64_inv hv1
    have hbvEq : bv = BitVec.ofNat 64 n := bv64_eq_ofNat (by omega) hbv
    subst hbvEq
    change h2 = Heaplet.ofBytesOnly b 0 raw at h2Eq
    change h = Heaplet.op (Heaplet.ofAllocBlk b .libcHeap bm) h2 at heq
    subst h2Eq heq
    have hbvNe0 : BitVec.ofNat 64 n ≠ 0 := by
      intro heq0
      have h0 := congrArg BitVec.toNat heq0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at h0
      have hzero : (0 : BitVec 64).toNat = 0 := rfl
      omega
    obtain ⟨blk, hblk, hdom, hblkSz, hfree, hholdsDrop, hsdDrop, hpresRoDrop⟩ :=
      Heaplet.holds_dropBlock (by omega : raw.length = bm.size) hcf hholds
    have hpreOk : LibcRel.ExtPre "realloc" [.ptr b 0 sub, .int .u64 (BitVec.ofNat 64 n)] m os :=
      ⟨⟨.null, m, os, .alloc (.realloc_oom b sub (BitVec.ofNat 64 n) hbvNe0 blk m os ⟨hblk, hdom⟩)⟩, trivial⟩
    refine ⟨⟨.ok .null m os, hpreOk, .alloc (.realloc_oom b sub (BitVec.ofNat 64 n) hbvNe0 blk m os ⟨hblk, hdom⟩)⟩, ?_⟩
    intro out hout
    cases out with
    | ub => exact False.elim (hout hpreOk)
    | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
    | ok rv m' os' =>
      rcases hout with ⟨_, hok⟩
      generalize hfn : ("realloc" : String) = fn at hok
      generalize hargs : ([Val.ptr b 0 sub, Val.int .u64 (BitVec.ofNat 64 n)] : List Val) = args at hok
      cases hok with
      | memStr hm => cases hm <;> simp at hfn
      | posixFd hp => cases hp <;> simp at hfn
      | alloc ha =>
        cases ha <;> first | (simp at hfn; done) | (simp at hargs; done) | skip
        case realloc_oom =>
          refine ⟨.null, .null, Heaplet.op (Heaplet.ofAllocBlk b .libcHeap bm) (Heaplet.ofBytesOnly b 0 raw),
            m, os, rfl, rfl, Or.inl ⟨rfl, ?_⟩, hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩
          exact ⟨Heaplet.ofAllocBlk b .libcHeap bm, Heaplet.ofBytesOnly b 0 raw, hc12, rfl,
            ⟨bm, hbmSz, hbmRw, hbmRo, hbmAl, hbmHeap, rfl⟩, ⟨by omega, raw, ⟨hrLen, hrMatch⟩, rfl⟩⟩
        case realloc_ok =>
          rename_i b' bid sub' n' hpos' hsz' base hbpos' hba blk' m1 hdisj' hblk' hfr' hal'
          injection hargs with hv0' htl
          injection hv0' with hbEq _ _
          injection htl with hv1' _
          injection hv1' with _ hbv'
          subst hbEq
          have hnEq : n' = n := nat_eq_of_bv64_eq hsz' hnLt hbv'.symm
          subst hnEq
          rw [hblk] at hblk'; cases hblk'.1
          rw [hfree] at hfr'; cases hfr'
          obtain ⟨hcAB, hcAllF, hholdsNew, hsdAlloc, hpresRoAlloc⟩ :=
            Heaplet.holds_alloc_block hholdsDrop hal'
          let initFn : Nat → MemByte := fun i => if i < blk.size then blk.bytes i else .undef
          let newRaw : List MemByte := (List.range n').map initFn
          have hnextLe : m.nextBlock ≤ m'.nextBlock := by
            simp only [Mem.alloc, Mem.allocArr, Prod.mk.injEq] at hal'
            rcases hal' with ⟨_, rfl⟩
            simp [Mem.dropBlock, Mem.nextBlock]
          have hblkBytes : ∀ i (hi : i < raw.length), blk.bytes i = raw[i]'hi := by
            intro i hi
            have hget : (Heaplet.op (Heaplet.op (Heaplet.ofAllocBlk b .libcHeap bm) (Heaplet.ofBytesOnly b 0 raw)) F).bytes (b, i) = some (raw[i]'hi) := by
              simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBytesOnly, Heaplet.empty, hi]
            obtain ⟨blk2, hblk2, _, hby⟩ := hholds.2.1 b i (raw[i]'hi) hget
            rw [hblk] at hblk2; cases hblk2
            exact hby
          refine ⟨.ptr bid 0 ⟨0, n', Nat.zero_le _⟩, .ptr bid 0 0 n',
            Heaplet.op (Heaplet.ofAllocBlk bid .libcHeap ⟨n', 16, .rw, base, []⟩) (Heaplet.ofBytesOnly bid 0 newRaw),
            m', os, rfl, rfl, Or.inr ⟨bid, by simp, ?_⟩, hcAllF, hholdsNew,
            hsdAlloc.trans hsdDrop, hnextLe, fun b0 rbs hro => hpresRoAlloc b0 rbs (hpresRoDrop b0 rbs hro), rfl⟩
          refine ⟨Heaplet.ofAllocBlk bid .libcHeap ⟨n', 16, .rw, base, []⟩, Heaplet.ofBytesOnly bid 0 newRaw, hcAB, rfl,
            ⟨⟨n', 16, .rw, base, []⟩, rfl, rfl, rfl, Nat.zero_lt_succ 15, fun _ => ⟨rfl, hba⟩, rfl⟩,
            ⟨by omega, newRaw, ⟨by simp [newRaw, holdLen]; omega, fun i hi => ?_⟩, rfl⟩⟩
          simp only [Int.toNat_natCast] at hi ⊢
          by_cases hlt : i < min n' oldBs.length
          · have hiTake : i < (oldBs.take n').length := by simp; omega
            rw [List.getElem_append_left hiTake, List.getElem_take]
            have hiOld : i < oldBs.length := by omega
            have hm := hrMatch i hiOld
            cases hch : oldBs[i]'hiOld with
            | none => trivial
            | some byte =>
              rw [hch] at hm
              dsimp only at hm
              have hiRaw : i < raw.length := by omega
              rw [List.getElem?_eq_getElem hiRaw, Option.some.injEq] at hm
              have hiBlk : i < blk.size := by omega
              have hiN : i < n' := by omega
              simp only [newRaw, List.getElem?_map, List.getElem?_range hiN, Option.map_some,
                initFn, hiBlk, ↓reduceIte, hblkBytes i hiRaw, hm]
          · have hge : (oldBs.take n').length ≤ i := by simp; omega
            rw [List.getElem_append_right hge]
            simp

/-- Soundness of C11 `memcpy(dst, src, n)`. -/
private theorem extValid_copy_disjoint (fnName : String) (hFn : fnName = "memcpy" ∨ fnName = "memmove")
    (bd bs dsz ssz : Nat) (doff soff : Int)
    (dstOld srcBs : List (Option UInt8)) (M : IProp Heaplet)
    (hM : ∀ hm, M hm → c99WritableBlock bd dsz hm ∧ c99ReadableBlock bs ssz hm) :
    (c99Logic LibcRel.ExtStep).ExtValid fnName
      (memcpySummary (c99Logic LibcRel.ExtStep) bd bs dsz ssz doff soff dstOld srcBs M) := by
  refine ⟨by rcases hFn with rfl | rfl <;> decide,
    c99SigTblKept_of_not_sig (by rcases hFn with rfl | rfl <;> decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  dsimp only [memcpySummary, c99Logic] at hpre
  rcases hpre with ⟨hP, hRest, hcPR, heqP, ⟨⟨dlo, dhi, slo, shi, rfl, hdLen, hnLt, hdoff, hdlo, hdhi, hdsz, hsoff, hslo, hshi, hssz⟩, rfl⟩,
    ⟨hMeta, hSlices, hcMS, heqR, hMetaP, ⟨hDst, hSrc, hcDS, heqS, ⟨_, dstRaw, ⟨hdrLen, _⟩, hDstEq⟩, ⟨_, srcRaw, ⟨hsrLen, hsrMatch⟩, hSrcEq⟩⟩⟩⟩
  change h = Heaplet.op Heaplet.empty hRest at heqP
  rw [Heaplet.op_emp_left] at heqP
  change hDst = Heaplet.ofBytesOnly bd doff.toNat dstRaw at hDstEq
  change hSrc = Heaplet.ofBytesOnly bs soff.toNat srcRaw at hSrcEq
  change hSlices = Heaplet.op hDst hSrc at heqS
  change hRest = Heaplet.op hMeta hSlices at heqR
  subst heqP heqR heqS hDstEq hSrcEq
  obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := mapM_triple_inv hmap
  obtain ⟨od, sd, rfl, hod, hsdlo, hsdhi⟩ := toAbsVal_ptr_inv hv0
  obtain ⟨os_, ss, rfl, hos, hsslo, hsshi⟩ := toAbsVal_ptr_inv hv1
  obtain ⟨bvn, rfl, hbvn⟩ := toAbsVal_u64_inv hv2
  have hbvnEq : bvn = BitVec.ofNat 64 srcBs.length := bv64_eq_ofNat (by omega) hbvn
  subst hbvnEq
  subst hod hos hsdlo hsdhi hsslo hsshi
  have ⟨hc_SF, hc_M_SF⟩ := Heaplet.compat_assoc hMeta (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) F hcMS hcf
  have hholdsM : Heaplet.Holds globals m (Heaplet.op hMeta (Heaplet.op (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) F)) := by
    rwa [← Heaplet.op_assoc hMeta _ F hcMS hcf]
  obtain ⟨hWrMeta, hRdMeta⟩ := hM hMeta hMetaP
  obtain ⟨blkD, hblkD, hbSzD, hblkDRw, hblkDRo⟩ := holds_of_c99WritableBlock hholdsM hWrMeta
  obtain ⟨blkS, hblkS, hbSzS⟩ := holds_of_c99ReadableBlock hholdsM hRdMeta
  -- Read `srcRaw` from `m`
  have ⟨hc_SrcF, hc_Dst_SrcF⟩ := Heaplet.compat_assoc (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) F hcDS hc_SF
  have hholdsSrc : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.op hMeta F))) := by
    have hc_S_MF : Heaplet.compat (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) (Heaplet.op hMeta F) := by
      have hcMF := Heaplet.compat_symm _ _ (Heaplet.compat_assoc (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) hMeta F (Heaplet.compat_symm _ _ hcMS) (by rwa [Heaplet.op_comm _ hMeta (Heaplet.compat_symm _ _ hcMS)])).1
      have hcomm : Heaplet.compat (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) (Heaplet.op hMeta F) := by
        have h1 := Heaplet.compat_symm _ _ hc_M_SF
        have h2 := Heaplet.compat_assoc hMeta (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) F hcMS hcf
        have h3 : Heaplet.compat (Heaplet.op F hMeta) (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) := by
          have hcFM := Heaplet.compat_symm _ _ (Heaplet.compat_assoc (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) hMeta F (Heaplet.compat_symm _ _ hcMS) (by rwa [Heaplet.op_comm _ hMeta (Heaplet.compat_symm _ _ hcMS)])).1
          rw [Heaplet.op_comm F hMeta hcFM]
          exact Heaplet.compat_symm _ _ (Heaplet.compat_assoc (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) hMeta F (Heaplet.compat_symm _ _ hcMS) (by rwa [Heaplet.op_comm _ hMeta (Heaplet.compat_symm _ _ hcMS)])).2
        exact Heaplet.compat_symm _ _ (by rw [Heaplet.op_comm hMeta F (Heaplet.compat_symm _ _ hcMF)]; exact h3)
      exact hcomm
    have hc_Src_DM : Heaplet.compat (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.op hMeta F)) := by
      have hcDS' := Heaplet.compat_symm _ _ hcDS
      rw [Heaplet.op_comm (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) hcDS] at hc_S_MF
      exact (Heaplet.compat_assoc _ _ _ hcDS' hc_S_MF).2
    have heqH : Heaplet.op (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.op hMeta F)) =
        Heaplet.op (Heaplet.op hMeta (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw))) F := by
      have hcMF : Heaplet.compat hMeta F :=
        (Heaplet.compat_assoc (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) hMeta F (Heaplet.compat_symm _ _ hcMS) (by rwa [Heaplet.op_comm _ hMeta (Heaplet.compat_symm _ _ hcMS)])).1
      rw [← Heaplet.op_assoc _ _ _ (Heaplet.compat_symm _ _ hcDS) (by rwa [Heaplet.op_comm _ _ hcDS] at hc_S_MF),
          Heaplet.op_comm (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.compat_symm _ _ hcDS),
          Heaplet.op_comm _ (Heaplet.op hMeta F) hc_S_MF,
          Heaplet.op_assoc hMeta F _ hcMF (Heaplet.compat_symm _ _ hc_S_MF),
          Heaplet.op_comm F _ (Heaplet.compat_symm _ _ hc_SF),
          ← Heaplet.op_assoc hMeta _ F hcMS hcf]
    rwa [heqH]
  have hosEq : os_ = Int64.ofInt os_.toInt.toNat := int64_eq_ofInt_toNat' hsoff
  have hodEq : od = Int64.ofInt od.toInt.toNat := int64_eq_ofInt_toNat' hdoff
  have hrdSrc : m.readBytes bs os_ ss srcBs.length = some srcRaw := by
    rw [hosEq, ← hsrLen]
    exact Heaplet.readBytes_ofBytesOnly hblkS hholdsSrc hslo (by rw [hsrLen]; exact hshi) (by omega)
  have hdis : Libc.disjointRanges bd od bs os_ srcBs.length = true :=
    disjointRanges_of_compat_ofBytesOnly hcDS hdoff hsoff (hdrLen.trans hdLen) hsrLen
  -- Repack for write: `ofBytesOnly bd od dstRaw` vs `op (ofBytesOnly bs os_ srcRaw) (op hMeta F)`
  have hcMF : Heaplet.compat hMeta F :=
    (Heaplet.compat_assoc (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) hMeta F (Heaplet.compat_symm _ _ hcMS) (by rwa [Heaplet.op_comm _ hMeta (Heaplet.compat_symm _ _ hcMS)])).1
  have hc_S_MF : Heaplet.compat (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) (Heaplet.op hMeta F) :=
    (Heaplet.compat_assoc (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) hMeta F (Heaplet.compat_symm _ _ hcMS) (by rwa [Heaplet.op_comm _ hMeta (Heaplet.compat_symm _ _ hcMS)])).2
  have ⟨hc_Src_MF, hc_Dst_SrcMF⟩ := Heaplet.compat_assoc (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.op hMeta F) hcDS hc_S_MF
  have hholdsDst : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.op (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.op hMeta F))) := by
    have heqH : Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.op (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.op hMeta F)) =
        Heaplet.op (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.op hMeta F)) := by
      have hcDS' := Heaplet.compat_symm _ _ hcDS
      rw [← Heaplet.op_assoc _ _ _ hcDS hc_S_MF,
          Heaplet.op_comm (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) hcDS,
          Heaplet.op_assoc _ _ _ hcDS' (by rwa [Heaplet.op_comm _ _ hcDS] at hc_S_MF)]
    rwa [heqH]
  obtain ⟨m', hwrDst, hc_newDst_SrcMF, hholdsNewDst, hsdEq, hpresRo⟩ :=
    Heaplet.writeBytes_ofBytesOnly (oldBs := dstRaw) (newBs := srcRaw) hblkD hblkDRw hblkDRo hc_Dst_SrcMF hholdsDst
      (by omega) hdlo (by rw [hsrLen]; exact hdhi) (by omega)
  have hwrDst' : m.writeBytes bd od sd srcRaw = some m' := by rw [hodEq]; exact hwrDst
  have hStep : LibcRel.ExtOk fnName [.ptr bd od sd, .ptr bs os_ ss, .int .u64 (BitVec.ofNat 64 srcBs.length)] m os (.ptr bd od sd) m' os := by
    rcases hFn with rfl | rfl
    · exact .memStr (.memcpy_ok bd bs od os_ sd ss srcBs.length srcRaw m m' os hdis hrdSrc hwrDst')
    · exact .memStr (.memmove_ok bd bs od os_ sd ss srcBs.length srcRaw m m' os hrdSrc hwrDst')
  have hpreOk : LibcRel.ExtPre fnName [.ptr bd od sd, .ptr bs os_ ss, .int .u64 (BitVec.ofNat 64 srcBs.length)] m os :=
    ⟨⟨.ptr bd od sd, m', os, hStep⟩, by rcases hFn with rfl | rfl <;> trivial⟩
  refine ⟨⟨.ok (.ptr bd od sd) m' os, hpreOk, hStep⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
  | ok rv mOut osOut =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : fnName = fn at hok
    generalize hargs : ([Val.ptr bd od sd, Val.ptr bs os_ ss, Val.int .u64 (BitVec.ofNat 64 srcBs.length)] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> rcases hFn with rfl | rfl <;> simp at hfn
    | posixFd hp => cases hp <;> rcases hFn with rfl | rfl <;> simp at hfn
    | memStr hm =>
      cases hm with
      | memcpy_zero_c2y dst' src' _ _ | memmove_zero_c2y dst' src' _ _ =>
        injection hargs with hd' htl1
        injection htl1 with hs' htl2
        injection htl2 with hn' _
        injection hn' with _ hbv0
        subst hd' hs'
        have hlen0 : srcBs.length = 0 := by
          have h0 := congrArg BitVec.toNat hbv0
          change (BitVec.ofNat 64 srcBs.length).toNat = (0 : BitVec 64).toNat at h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : srcBs.length < 2 ^ 64)] at h0
          exact h0
        have hsrNil : srcRaw = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hdrNil : dstRaw = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hsrNil hdrNil
        refine ⟨.ptr bd od sd, .ptr bd od.toInt sd.lo sd.hi,
          Heaplet.op hMeta (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat []) (Heaplet.ofBytesOnly bs os_.toInt.toNat [])),
          m, os, rfl, rfl, ?_, hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩
        refine ⟨Heaplet.empty, _, Heaplet.compat_emp_left _, (Heaplet.op_emp_left _).symm, ⟨rfl, rfl⟩,
          hMeta, _, hcMS, rfl, hMetaP, Heaplet.ofBytesOnly bd od.toInt.toNat [], Heaplet.ofBytesOnly bs os_.toInt.toNat [], hcDS, rfl,
          ⟨hdoff, [], ⟨hsrLen, hsrMatch⟩, rfl⟩, ⟨hsoff, [], ⟨hsrLen, hsrMatch⟩, rfl⟩⟩
      | memcpy_ok bd' bs' od' os' sd' ss' n' bytes' _ _ _ _ hrd' hwr'
      | memmove_ok bd' bs' od' os' sd' ss' n' bytes' _ _ _ hrd' hwr' =>
        injection hargs with hd' htl1
        injection htl1 with hs' htl2
        injection htl2 with hn' _
        injection hd' with hb1 ho1 hs1
        injection hs' with hb2 ho2 hs2
        injection hn' with _ hbv'
        subst hb1 ho1 hs1 hb2 ho2 hs2
        have hn'Lt : n' < 2 ^ 63 := readBytes_len_lt hrd'
        have hnEq : n' = srcBs.length := nat_eq_of_bv64_eq hn'Lt hnLt hbv'.symm
        subst hnEq
        rw [hrdSrc] at hrd'; cases hrd'
        rw [hwrDst'] at hwr'; cases hwr'
        have hc_newDS : Heaplet.compat (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) := by
          have h1 := Heaplet.compat_symm _ _ hc_newDst_SrcMF
          rw [Heaplet.op_comm _ (Heaplet.op hMeta F) hc_Src_MF] at h1
          exact Heaplet.compat_symm _ _ (Heaplet.compat_assoc (Heaplet.op hMeta F) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.compat_symm _ _ hc_Src_MF) h1).1
        have hc_newS_MF : Heaplet.compat (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) (Heaplet.op hMeta F) := by
          have h1 := Heaplet.compat_symm _ _ hc_newDst_SrcMF
          rw [Heaplet.op_comm _ (Heaplet.op hMeta F) hc_Src_MF] at h1
          have h2 := (Heaplet.compat_assoc (Heaplet.op hMeta F) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.compat_symm _ _ hc_Src_MF) h1).2
          have h3 := Heaplet.compat_symm _ _ h2
          rwa [Heaplet.op_comm (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.compat_symm _ _ hc_newDS)] at h3
        have hc_M_newS : Heaplet.compat hMeta (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)) := by
          have h1 := Heaplet.compat_symm _ _ hc_newS_MF
          rw [Heaplet.op_comm hMeta F hcMF] at h1
          exact (Heaplet.compat_assoc F hMeta _ (Heaplet.compat_symm _ _ hcMF) h1).1
        have hc_MnewS_F : Heaplet.compat (Heaplet.op hMeta (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw))) F := by
          have h1 := Heaplet.compat_symm _ _ hc_newS_MF
          rw [Heaplet.op_comm hMeta F hcMF] at h1
          exact Heaplet.compat_symm _ _ (Heaplet.compat_assoc F hMeta _ (Heaplet.compat_symm _ _ hcMF) h1).2
        have hholdsOut : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op hMeta (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw))) F) := by
          have heqH : Heaplet.op (Heaplet.op hMeta (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw))) F =
              Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.op (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw) (Heaplet.op hMeta F)) := by
            rw [← Heaplet.op_assoc _ _ (Heaplet.op hMeta F) hc_newDS hc_newS_MF,
                Heaplet.op_comm _ (Heaplet.op hMeta F) hc_newS_MF,
                Heaplet.op_comm hMeta F hcMF,
                Heaplet.op_assoc F hMeta _ (Heaplet.compat_symm _ _ hcMF) (by rw [Heaplet.op_comm F hMeta (Heaplet.compat_symm _ _ hcMF)]; exact Heaplet.compat_symm _ _ hc_newS_MF),
                Heaplet.op_comm F _ (Heaplet.compat_symm _ _ hc_MnewS_F)]
          rwa [heqH]
        have hnbEq : m'.nextBlock = m.nextBlock := Heaplet.writeBytes_nextBlock hwrDst
        refine ⟨.ptr bd od sd, .ptr bd od.toInt sd.lo sd.hi,
          Heaplet.op hMeta (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw) (Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw)),
          m', os, rfl, rfl, ?_, hc_MnewS_F, hholdsOut, hsdEq, by rw [hnbEq]; exact Nat.le_refl _, hpresRo, rfl⟩
        refine ⟨Heaplet.empty, _, Heaplet.compat_emp_left _, (Heaplet.op_emp_left _).symm, ⟨rfl, rfl⟩,
          hMeta, _, hc_M_newS, rfl, hMetaP, Heaplet.ofBytesOnly bd od.toInt.toNat srcRaw, Heaplet.ofBytesOnly bs os_.toInt.toNat srcRaw, hc_newDS, rfl,
          ⟨hdoff, srcRaw, ⟨hsrLen, hsrMatch⟩, rfl⟩, ⟨hsoff, srcRaw, ⟨hsrLen, hsrMatch⟩, rfl⟩⟩
      | _ => rcases hFn with rfl | rfl <;> simp at hfn

theorem extValid_memcpy
    (bd bs dsz ssz : Nat) (doff soff : Int)
    (dstOld srcBs : List (Option UInt8)) (M : IProp Heaplet)
    (hM : ∀ hm, M hm → c99WritableBlock bd dsz hm ∧ c99ReadableBlock bs ssz hm) :
    (c99Logic LibcRel.ExtStep).ExtValid "memcpy"
      (memcpySummary (c99Logic LibcRel.ExtStep) bd bs dsz ssz doff soff dstOld srcBs M) :=
  extValid_copy_disjoint "memcpy" (.inl rfl) bd bs dsz ssz doff soff dstOld srcBs M hM

theorem extValid_memmove_disjoint
    (bd bs dsz ssz : Nat) (doff soff : Int)
    (dstOld srcBs : List (Option UInt8)) (M : IProp Heaplet)
    (hM : ∀ hm, M hm → c99WritableBlock bd dsz hm ∧ c99ReadableBlock bs ssz hm) :
    (c99Logic LibcRel.ExtStep).ExtValid "memmove"
      (memcpySummary (c99Logic LibcRel.ExtStep) bd bs dsz ssz doff soff dstOld srcBs M) :=
  extValid_copy_disjoint "memmove" (.inr rfl) bd bs dsz ssz doff soff dstOld srcBs M hM

private theorem ofBytesOnly_split3 (b : BlockId) (baseOff rel n : Nat) (raw : List MemByte)
    (hle : rel + n ≤ raw.length) :
    let p := raw.take rel
    let mid := (raw.drop rel).take n
    let s := raw.drop (rel + n)
    Heaplet.compat (Heaplet.ofBytesOnly b baseOff p) (Heaplet.ofBytesOnly b (baseOff + rel) mid) ∧
    Heaplet.compat (Heaplet.op (Heaplet.ofBytesOnly b baseOff p) (Heaplet.ofBytesOnly b (baseOff + rel) mid))
                   (Heaplet.ofBytesOnly b (baseOff + rel + n) s) ∧
    Heaplet.ofBytesOnly b baseOff raw =
      Heaplet.op (Heaplet.op (Heaplet.ofBytesOnly b baseOff p) (Heaplet.ofBytesOnly b (baseOff + rel) mid))
                 (Heaplet.ofBytesOnly b (baseOff + rel + n) s) := by
  dsimp only
  have hpLen : (raw.take rel).length = rel := by simp; omega
  have hmLen : ((raw.drop rel).take n).length = n := by simp; omega
  have hrawEq : raw = (raw.take rel ++ (raw.drop rel).take n) ++ raw.drop (rel + n) := by
    rw [List.append_assoc]
    have hdrop : (raw.drop rel).take n ++ raw.drop (rel + n) = raw.drop rel := by
      have : raw.drop (rel + n) = (raw.drop rel).drop n := by rw [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [hdrop, List.take_append_drop]
  have hc1 : Heaplet.compat (Heaplet.ofBytesOnly b baseOff (raw.take rel))
      (Heaplet.ofBytesOnly b (baseOff + rel) ((raw.drop rel).take n)) := by
    have := Heaplet.compat_ofBytesOnly_append b baseOff (raw.take rel) ((raw.drop rel).take n)
    rwa [hpLen] at this
  have hApp1 : Heaplet.ofBytesOnly b baseOff (raw.take rel ++ (raw.drop rel).take n) =
      Heaplet.op (Heaplet.ofBytesOnly b baseOff (raw.take rel))
                 (Heaplet.ofBytesOnly b (baseOff + rel) ((raw.drop rel).take n)) := by
    have := Heaplet.ofBytesOnly_append b baseOff (raw.take rel) ((raw.drop rel).take n)
    rwa [hpLen] at this
  have hlen12 : (raw.take rel ++ (raw.drop rel).take n).length = rel + n := by simp [hpLen, hmLen]
  have hc2 : Heaplet.compat
      (Heaplet.op (Heaplet.ofBytesOnly b baseOff (raw.take rel)) (Heaplet.ofBytesOnly b (baseOff + rel) ((raw.drop rel).take n)))
      (Heaplet.ofBytesOnly b (baseOff + rel + n) (raw.drop (rel + n))) := by
    rw [← hApp1]
    have := Heaplet.compat_ofBytesOnly_append b baseOff (raw.take rel ++ (raw.drop rel).take n) (raw.drop (rel + n))
    rw [hlen12, ← Nat.add_assoc] at this
    exact this
  have hApp2 := Heaplet.ofBytesOnly_append b baseOff (raw.take rel ++ (raw.drop rel).take n) (raw.drop (rel + n))
  rw [← hrawEq, hApp1, hlen12, ← Nat.add_assoc] at hApp2
  exact ⟨hc1, hc2, hApp2⟩

private theorem readBytes_ofBytesOnly_sub {globals : GlobalAddrEnv} {m : Mem} {F : Heaplet}
    {b : BlockId} {baseOff rel n : Nat} {fullRaw : List MemByte} {blk : Block} {sub : SubObj}
    (hblk : m.blocks b = some blk)
    (hh : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytesOnly b baseOff fullRaw) F))
    (hle : rel + n ≤ fullRaw.length)
    (hlo : sub.lo ≤ baseOff + rel) (hhi : baseOff + rel + n ≤ sub.hi) (hsz : sub.hi ≤ blk.size) :
    m.readBytes b (Int64.ofInt ((baseOff : Int) + (rel : Int))) sub n = some ((fullRaw.drop rel).take n) := by
  have hmLen : ((fullRaw.drop rel).take n).length = n := by simp; omega
  have hoffLt : baseOff + rel < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  have hoffToInt : (Int64.ofInt ((baseOff : Int) + (rel : Int))).toInt = ((baseOff + rel : Nat) : Int) := by
    rw [← Int.natCast_add]
    have h1 : (Int64.ofInt ((baseOff + rel : Nat) : Int)).toInt = (BitVec.ofInt 64 ((baseOff + rel : Nat) : Int)).toInt := rfl
    rw [h1, BitVec.toInt_ofInt]
    change Int.bmod _ (2 ^ 64 : Nat) = _
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsubOk : Mem.inSubBounds blk sub (Int64.ofInt ((baseOff : Int) + (rel : Int))) n = true := by
    simp only [Mem.inSubBounds, hoffToInt, Int.toNat_natCast, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  simp only [Mem.readBytes, hblk, bind, Option.bind, guard, hsubOk, ↓reduceIte, pure, Pure.pure,
    Option.some.injEq, hoffToInt, Int.toNat_natCast]
  apply List.ext_getElem (by simp [hmLen])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  have hiN : i < n := by omega
  have hiFull : rel + i < fullRaw.length := by omega
  have hget : (Heaplet.op (Heaplet.ofBytesOnly b baseOff fullRaw) F).bytes (b, baseOff + rel + i) =
      some (fullRaw[rel + i]'hiFull) := by
    have h1 : baseOff ≤ baseOff + rel + i := by omega
    have h2 : baseOff + rel + i < baseOff + fullRaw.length := by omega
    have h3 : baseOff + rel + i - baseOff = rel + i := by omega
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofBytesOnly, Heaplet.empty, h1, h2, h3, hiFull]
  obtain ⟨blk2, hblk2, _, hby⟩ := hh.2.1 b (baseOff + rel + i) (fullRaw[rel + i]'hiFull) hget
  rw [hblk] at hblk2; cases hblk2
  rw [hby]
  simp [List.getElem_take, List.getElem_drop]

private theorem writeBytes_ofBytesOnly_sub {globals : GlobalAddrEnv} {m : Mem} {F : Heaplet}
    {b : BlockId} {baseOff rel n : Nat} {fullRaw newSlice : List MemByte} {blk : Block} {sub : SubObj}
    (hblk : m.blocks b = some blk)
    (hblkRw : blk.perm = .rw)
    (hblkRo : blk.roRanges = [])
    (hcf : Heaplet.compat (Heaplet.ofBytesOnly b baseOff fullRaw) F)
    (hh : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytesOnly b baseOff fullRaw) F))
    (hle : rel + n ≤ fullRaw.length)
    (hnewLen : newSlice.length = n)
    (hlo : sub.lo ≤ baseOff + rel) (hhi : baseOff + rel + n ≤ sub.hi) (hsz : sub.hi ≤ blk.size) :
    let updated := fullRaw.take rel ++ newSlice ++ fullRaw.drop (rel + n)
    ∃ m',
      m.writeBytes b (Int64.ofInt (baseOff + rel)) sub newSlice = some m' ∧
      Heaplet.compat (Heaplet.ofBytesOnly b baseOff updated) F ∧
      Heaplet.Holds globals m' (Heaplet.op (Heaplet.ofBytesOnly b baseOff updated) F) ∧
      m'.stackDepth = m.stackDepth ∧
      m'.nextBlock = m.nextBlock ∧
      (∀ b' rbs, m.hasRoCStr b' rbs → m'.hasRoCStr b' rbs) := by
  dsimp only
  let p := fullRaw.take rel
  let mid := (fullRaw.drop rel).take n
  let s := fullRaw.drop (rel + n)
  let hP := Heaplet.ofBytesOnly b baseOff p
  let hMid := Heaplet.ofBytesOnly b (baseOff + rel) mid
  let hS := Heaplet.ofBytesOnly b (baseOff + rel + n) s
  obtain ⟨hcPM, hcPM_S, hSplitEq⟩ := ofBytesOnly_split3 b baseOff rel n fullRaw hle
  rw [hSplitEq] at hcf hh
  -- Reassociate `((hP ∗ hMid) ∗ hS) ∗ F` to `hMid ∗ (hP ∗ (hS ∗ F))`
  have ⟨hc_SF, hc_PM_SF⟩ := Heaplet.compat_assoc (Heaplet.op hP hMid) hS F hcPM_S hcf
  have hcommPM : Heaplet.compat (Heaplet.op hMid hP) (Heaplet.op hS F) := by
    rwa [Heaplet.op_comm hP hMid hcPM] at hc_PM_SF
  have ⟨hc_P_SF, hc_Mid_PSF⟩ := Heaplet.compat_assoc hMid hP (Heaplet.op hS F) (Heaplet.compat_symm _ _ hcPM) hcommPM
  have hholdsMid : Heaplet.Holds globals m (Heaplet.op hMid (Heaplet.op hP (Heaplet.op hS F))) := by
    have heqH : Heaplet.op hMid (Heaplet.op hP (Heaplet.op hS F)) = Heaplet.op (Heaplet.op (Heaplet.op hP hMid) hS) F := by
      rw [← Heaplet.op_assoc hMid hP (Heaplet.op hS F) (Heaplet.compat_symm _ _ hcPM) hcommPM,
          Heaplet.op_comm hMid hP (Heaplet.compat_symm _ _ hcPM),
          ← Heaplet.op_assoc (Heaplet.op hP hMid) hS F hcPM_S hcf]
    rwa [heqH]
  have hmLen : mid.length = n := by simp [mid]; omega
  obtain ⟨m', hwr, hc_newMid_PSF, hholdsNew, hsdEq, hpresRo⟩ :=
    Heaplet.writeBytes_ofBytesOnly (oldBs := mid) (newBs := newSlice) hblk hblkRw hblkRo hc_Mid_PSF hholdsMid
      (by omega) hlo (by rw [hnewLen]; exact hhi) hsz
  let hNewMid := Heaplet.ofBytesOnly b (baseOff + rel) newSlice
  have hc_P_newMid : Heaplet.compat hP hNewMid := by
    have h1 := Heaplet.compat_symm _ _ hc_newMid_PSF
    rw [Heaplet.op_comm hP (Heaplet.op hS F) hc_P_SF] at h1
    exact (Heaplet.compat_assoc (Heaplet.op hS F) hP hNewMid (Heaplet.compat_symm _ _ hc_P_SF) h1).1
  have hc_PnewMid_SF : Heaplet.compat (Heaplet.op hP hNewMid) (Heaplet.op hS F) := by
    have h1 := Heaplet.compat_symm _ _ hc_newMid_PSF
    rw [Heaplet.op_comm hP (Heaplet.op hS F) hc_P_SF] at h1
    exact Heaplet.compat_symm _ _ (Heaplet.compat_assoc (Heaplet.op hS F) hP hNewMid (Heaplet.compat_symm _ _ hc_P_SF) h1).2
  have hc_PnewMid_S : Heaplet.compat (Heaplet.op hP hNewMid) hS := by
    have h1 := Heaplet.compat_symm _ _ hc_PnewMid_SF
    rw [Heaplet.op_comm hS F hc_SF] at h1
    exact Heaplet.compat_symm _ _ (Heaplet.compat_assoc F hS (Heaplet.op hP hNewMid) (Heaplet.compat_symm _ _ hc_SF) h1).1
  have hc_Updated_F : Heaplet.compat (Heaplet.op (Heaplet.op hP hNewMid) hS) F := by
    have h1 := Heaplet.compat_symm _ _ hc_PnewMid_SF
    rw [Heaplet.op_comm hS F hc_SF] at h1
    have h2 := (Heaplet.compat_assoc F hS (Heaplet.op hP hNewMid) (Heaplet.compat_symm _ _ hc_SF) h1).2
    rw [Heaplet.op_comm hS (Heaplet.op hP hNewMid) (Heaplet.compat_symm _ _ hc_PnewMid_S)] at h2
    exact Heaplet.compat_symm _ _ h2
  have hUpdatedEq : Heaplet.ofBytesOnly b baseOff (p ++ newSlice ++ s) = Heaplet.op (Heaplet.op hP hNewMid) hS := by
    have hpLen : p.length = rel := by simp [p]; omega
    have hlen12 : (p ++ newSlice).length = rel + n := by simp [hpLen, hnewLen]
    rw [Heaplet.ofBytesOnly_append, Heaplet.ofBytesOnly_append, hpLen, hlen12, ← Nat.add_assoc]
  have hholdsOut : Heaplet.Holds globals m' (Heaplet.op (Heaplet.ofBytesOnly b baseOff (p ++ newSlice ++ s)) F) := by
    rw [hUpdatedEq]
    have heqH : Heaplet.op (Heaplet.op (Heaplet.op hP hNewMid) hS) F =
        Heaplet.op hNewMid (Heaplet.op hP (Heaplet.op hS F)) := by
      rw [Heaplet.op_assoc (Heaplet.op hP hNewMid) hS F hc_PnewMid_S hc_Updated_F,
          Heaplet.op_comm hP hNewMid hc_P_newMid,
          Heaplet.op_assoc hNewMid hP (Heaplet.op hS F) (Heaplet.compat_symm _ _ hc_P_newMid) (by rwa [Heaplet.op_comm hP hNewMid hc_P_newMid] at hc_PnewMid_SF)]
    rwa [heqH]
  exact ⟨m', hwr, by rwa [hUpdatedEq], hholdsOut, hsdEq, Heaplet.writeBytes_nextBlock hwr, hpresRo⟩

/-- Soundness of C11 `memmove(dst, src, n)` (supporting arbitrary intra-block overlap). -/
theorem extValid_memmove
    (b sz : Nat) (baseOff : Int) (fullBs : List (Option UInt8)) (M : IProp Heaplet)
    (dstOff srcOff : Int) (n : Nat)
    (hM : ∀ hm, M hm → c99WritableBlock b sz hm) :
    (c99Logic LibcRel.ExtStep).ExtValid "memmove"
      (memmoveSummary (c99Logic LibcRel.ExtStep) b sz baseOff fullBs M dstOff srcOff n) := by
  refine ⟨by decide, c99SigTblKept_of_not_sig (by decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  dsimp only [memmoveSummary, c99Logic] at hpre
  rcases hpre with ⟨hP, hRest, _, heqP,
    ⟨⟨dlo, dhi, slo, shi, rfl, hnLt, hbase0, hbaseDst, hbaseSrc, hdlo, hdhi, hdsz, hslo, hshi, hssz, hdRelLen, hsRelLen⟩, rfl⟩,
    ⟨hMeta, hSl, hcMS, heqR, hMetaP, ⟨_, fullRaw, ⟨hfLen, hfMatch⟩, hSlEq⟩⟩⟩
  change h = Heaplet.op Heaplet.empty hRest at heqP
  rw [Heaplet.op_emp_left] at heqP
  change hSl = Heaplet.ofBytesOnly b baseOff.toNat fullRaw at hSlEq
  change hRest = Heaplet.op hMeta hSl at heqR
  subst heqP heqR hSlEq
  obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := mapM_triple_inv hmap
  obtain ⟨od, sd, rfl, hod, hsdlo, hsdhi⟩ := toAbsVal_ptr_inv hv0
  obtain ⟨os_, ss, rfl, hos, hsslo, hsshi⟩ := toAbsVal_ptr_inv hv1
  obtain ⟨bvn, rfl, hbvn⟩ := toAbsVal_u64_inv hv2
  have hbvnEq : bvn = BitVec.ofNat 64 n := bv64_eq_ofNat (by omega) hbvn
  subst hbvnEq hod hos hsdlo hsdhi hsslo hsshi
  have ⟨hc_SlF, hc_M_SlF⟩ := Heaplet.compat_assoc hMeta (Heaplet.ofBytesOnly b baseOff.toNat fullRaw) F hcMS hcf
  have hholdsM : Heaplet.Holds globals m (Heaplet.op hMeta (Heaplet.op (Heaplet.ofBytesOnly b baseOff.toNat fullRaw) F)) := by
    rwa [← Heaplet.op_assoc hMeta _ F hcMS hcf]
  obtain ⟨blk, hblk, hbSz, hblkRw, hblkRo⟩ := holds_of_c99WritableBlock hholdsM (hM hMeta hMetaP)
  -- Repack `op (op hMeta (ofBytesOnly ...)) F` as `op (ofBytesOnly ...) (op hMeta F)`
  have hc_Sl_MF : Heaplet.compat (Heaplet.ofBytesOnly b baseOff.toNat fullRaw) (Heaplet.op hMeta F) := by
    have h1 := Heaplet.compat_symm _ _ hc_M_SlF
    have h2 : Heaplet.compat (Heaplet.op (Heaplet.ofBytesOnly b baseOff.toNat fullRaw) hMeta) F := by
      rwa [Heaplet.op_comm hMeta _ hcMS] at hcf
    exact (Heaplet.compat_assoc _ hMeta F (Heaplet.compat_symm _ _ hcMS) h2).2
  have hcMF : Heaplet.compat hMeta F :=
    (Heaplet.compat_assoc _ hMeta F (Heaplet.compat_symm _ _ hcMS) (by rwa [Heaplet.op_comm hMeta _ hcMS] at hcf)).1
  have hholdsSl : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytesOnly b baseOff.toNat fullRaw) (Heaplet.op hMeta F)) := by
    have heqH : Heaplet.op (Heaplet.ofBytesOnly b baseOff.toNat fullRaw) (Heaplet.op hMeta F) =
        Heaplet.op (Heaplet.op hMeta (Heaplet.ofBytesOnly b baseOff.toNat fullRaw)) F := by
      rw [← Heaplet.op_assoc _ hMeta F (Heaplet.compat_symm _ _ hcMS) (by rwa [Heaplet.op_comm hMeta _ hcMS] at hcf),
          Heaplet.op_comm _ hMeta (Heaplet.compat_symm _ _ hcMS)]
    rwa [heqH]
  let dRel := (od.toInt - baseOff).toNat
  let sRel := (os_.toInt - baseOff).toNat
  have hsAdd : baseOff.toNat + sRel = os_.toInt.toNat := by dsimp only [sRel]; omega
  have hdAdd : baseOff.toNat + dRel = od.toInt.toNat := by dsimp only [dRel]; omega
  have hosEq : os_ = Int64.ofInt ((baseOff.toNat : Int) + (sRel : Int)) := by
    rw [← Int.natCast_add, hsAdd]; exact int64_eq_ofInt_toNat' (by omega)
  have hodEq : od = Int64.ofInt ((baseOff.toNat : Int) + (dRel : Int)) := by
    rw [← Int.natCast_add, hdAdd]; exact int64_eq_ofInt_toNat' (by omega)
  let movedRaw := (fullRaw.drop sRel).take n
  have hrd : m.readBytes b os_ ss n = some movedRaw := by
    rw [hosEq]
    exact readBytes_ofBytesOnly_sub hblk hholdsSl (by omega) (by omega) (by omega) (by omega)
  have hmovedLen : movedRaw.length = n := by simp [movedRaw]; omega
  obtain ⟨m', hwr, hc_upd_MF, hholdsUpd, hsdEq, hnbEq, hpresRo⟩ :=
    writeBytes_ofBytesOnly_sub hblk hblkRw hblkRo hc_Sl_MF hholdsSl (rel := dRel) (n := n) (sub := sd) (by omega) hmovedLen (by omega) (by omega) (by omega)
  have hwr' : m.writeBytes b od sd movedRaw = some m' := by rw [hodEq]; exact hwr
  let updatedRaw := fullRaw.take dRel ++ movedRaw ++ fullRaw.drop (dRel + n)
  have hpreOk : LibcRel.ExtPre "memmove" [.ptr b od sd, .ptr b os_ ss, .int .u64 (BitVec.ofNat 64 n)] m os :=
    ⟨⟨.ptr b od sd, m', os, .memStr (.memmove_ok b b od os_ sd ss n movedRaw m m' os hrd hwr')⟩, trivial⟩
  refine ⟨⟨.ok (.ptr b od sd) m' os, hpreOk, .memStr (.memmove_ok b b od os_ sd ss n movedRaw m m' os hrd hwr')⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
  | ok rv mOut osOut =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("memmove" : String) = fn at hok
    generalize hargs : ([Val.ptr b od sd, Val.ptr b os_ ss, Val.int .u64 (BitVec.ofNat 64 n)] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | posixFd hp => cases hp <;> simp at hfn
    | memStr hm =>
      cases hm <;> first | (simp at hfn; done) | skip
      case memmove_zero_c2y =>
        rename_i dst' src' _ _
        injection hargs with hd' htl1
        injection htl1 with hs' htl2
        injection htl2 with hn' _
        injection hn' with _ hbv0
        subst hd' hs'
        have hn0 : n = 0 := by
          have h0 := congrArg BitVec.toNat hbv0
          change (BitVec.ofNat 64 n).toNat = (0 : BitVec 64).toNat at h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at h0
          exact h0
        subst hn0
        have hsp : spliceOptBytes fullBs dRel ((fullBs.drop sRel).take 0) = fullBs := by
          simp [spliceOptBytes]
        refine ⟨.ptr b od sd, .ptr b od.toInt sd.lo sd.hi,
          Heaplet.op hMeta (Heaplet.ofBytesOnly b baseOff.toNat fullRaw),
          m, os, rfl, rfl, ?_, hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩
        refine ⟨Heaplet.empty, _, Heaplet.compat_emp_left _, (Heaplet.op_emp_left _).symm, ⟨rfl, rfl⟩,
          hMeta, _, hcMS, rfl, hMetaP, hbase0, fullRaw, by rw [hsp]; exact ⟨hfLen, hfMatch⟩, rfl⟩
      case memmove_ok =>
        rename_i bd' bs' od' os' sd' ss' n' bytes' hrd' hwr2
        injection hargs with hd' htl1
        injection htl1 with hs' htl2
        injection htl2 with hn' _
        injection hd' with hb1 ho1 hs1
        injection hs' with hb2 ho2 hs2
        injection hn' with _ hbv'
        subst hb1 ho1 hs1 hb2 ho2 hs2
        have hn'Lt : n' < 2 ^ 63 := readBytes_len_lt hrd'
        have hnEq : n' = n := nat_eq_of_bv64_eq hn'Lt hnLt hbv'.symm
        subst n'
        rw [hrd, Option.some.injEq] at hrd'
        rw [← hrd'] at hwr2
        rw [hwr'] at hwr2; cases hwr2
        have hc_M_upd : Heaplet.compat hMeta (Heaplet.ofBytesOnly b baseOff.toNat updatedRaw) := by
          have h1 := Heaplet.compat_symm _ _ hc_upd_MF
          rw [Heaplet.op_comm hMeta F hcMF] at h1
          exact (Heaplet.compat_assoc F hMeta _ (Heaplet.compat_symm _ _ hcMF) h1).1
        have hc_Mupd_F : Heaplet.compat (Heaplet.op hMeta (Heaplet.ofBytesOnly b baseOff.toNat updatedRaw)) F := by
          have h1 := Heaplet.compat_symm _ _ hc_upd_MF
          rw [Heaplet.op_comm hMeta F hcMF] at h1
          exact Heaplet.compat_symm _ _ (Heaplet.compat_assoc F hMeta _ (Heaplet.compat_symm _ _ hcMF) h1).2
        have hholdsOut : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op hMeta (Heaplet.ofBytesOnly b baseOff.toNat updatedRaw)) F) := by
          have heqH : Heaplet.op (Heaplet.op hMeta (Heaplet.ofBytesOnly b baseOff.toNat updatedRaw)) F =
              Heaplet.op (Heaplet.ofBytesOnly b baseOff.toNat updatedRaw) (Heaplet.op hMeta F) := by
            rw [Heaplet.op_comm hMeta _ hc_M_upd,
                Heaplet.op_assoc _ hMeta F (Heaplet.compat_symm _ _ hc_M_upd) (by rwa [Heaplet.op_comm hMeta _ hc_M_upd] at hc_Mupd_F)]
          rwa [heqH]
        -- Show `bytesMatch (spliceOptBytes fullBs dRel ((fullBs.drop sRel).take n)) updatedRaw`
        have hMatchUpd : bytesMatch (spliceOptBytes fullBs dRel ((fullBs.drop sRel).take n)) updatedRaw := by
          have hmtLen : ((fullBs.drop sRel).take n).length = n := by simp; omega
          have hlenEq : updatedRaw.length = (spliceOptBytes fullBs dRel ((fullBs.drop sRel).take n)).length := by
            simp [updatedRaw, movedRaw, spliceOptBytes, hfLen]; omega
          refine ⟨hlenEq, fun i hi => ?_⟩
          have hiFull : i < fullBs.length := by simp [spliceOptBytes, hmtLen] at hi; omega
          by_cases h1 : i < dRel
          · have h1t : i < (fullBs.take dRel).length := by simp; omega
            have h1rt : i < (fullRaw.take dRel).length := by simp [hfLen]; omega
            simp only [spliceOptBytes, List.append_assoc, List.getElem_append_left h1t, List.getElem_take]
            have hm := hfMatch i (by omega)
            cases hch : fullBs[i]'(by omega) with
            | none => trivial
            | some byte =>
              rw [hch] at hm; dsimp only at hm ⊢
              simp only [updatedRaw, List.append_assoc, List.getElem?_append_left h1rt,
                List.getElem?_take, h1, ↓reduceIte, hm]
          · by_cases h2 : i < dRel + n
            · have hge : (fullBs.take dRel).length ≤ i := by simp; omega
              have hgeR : (fullRaw.take dRel).length ≤ i := by simp [hfLen]; omega
              have hsubEq : i - (fullBs.take dRel).length = i - dRel := by simp [Nat.min_eq_left (by omega : dRel ≤ fullBs.length)]
              have hsubEqR : i - (fullRaw.take dRel).length = i - dRel := by simp [hfLen, Nat.min_eq_left (by omega : dRel ≤ fullBs.length)]
              have hj : i - dRel < ((fullBs.drop sRel).take n).length := by simp; omega
              have hjR : i - dRel < movedRaw.length := by simp [movedRaw, hfLen]; omega
              have hElemB : (spliceOptBytes fullBs dRel ((fullBs.drop sRel).take n))[i]'hi = fullBs[sRel + (i - dRel)]'(by omega) := by
                simp only [spliceOptBytes, List.append_assoc, List.getElem_append_right hge, hsubEq,
                  List.getElem_append_left hj, List.getElem_take, List.getElem_drop]
              have hElemR : updatedRaw[i]? = fullRaw[sRel + (i - dRel)]? := by
                simp only [updatedRaw, List.append_assoc, List.getElem?_append_right hgeR, hsubEqR,
                  List.getElem?_append_left hjR, movedRaw, List.getElem?_take,
                  (by omega : i - dRel < n), ↓reduceIte, List.getElem?_drop]
              rw [hElemB, hElemR]
              exact hfMatch (sRel + (i - dRel)) (by omega)
            · have hge1 : (fullBs.take dRel ++ (fullBs.drop sRel).take n).length ≤ i := by simp [hmtLen]; omega
              have hge1R : (fullRaw.take dRel ++ movedRaw).length ≤ i := by simp [hmovedLen, hfLen]; omega
              have hlen1 : (fullBs.take dRel ++ (fullBs.drop sRel).take n).length = dRel + n := by simp [hmtLen]; omega
              have hlen1R : (fullRaw.take dRel ++ movedRaw).length = dRel + n := by simp [hmovedLen, hfLen]; omega
              have hElemB : (spliceOptBytes fullBs dRel ((fullBs.drop sRel).take n))[i]'hi = fullBs[dRel + n + (i - (dRel + n))]'(by omega) := by
                simp only [spliceOptBytes, List.getElem_append_right hge1, hlen1, hmtLen, List.getElem_drop]
              have hElemR : updatedRaw[i]? = fullRaw[dRel + n + (i - (dRel + n))]? := by
                simp only [updatedRaw, List.getElem?_append_right hge1R, hlen1R, List.getElem?_drop]
              rw [hElemB, hElemR]
              exact hfMatch (dRel + n + (i - (dRel + n))) (by omega)
        refine ⟨.ptr b od sd, .ptr b od.toInt sd.lo sd.hi,
          Heaplet.op hMeta (Heaplet.ofBytesOnly b baseOff.toNat updatedRaw),
          m', os, rfl, rfl, ?_, hc_Mupd_F, hholdsOut, hsdEq, by rw [hnbEq]; exact Nat.le_refl _, hpresRo, rfl⟩
        refine ⟨Heaplet.empty, _, Heaplet.compat_emp_left _, (Heaplet.op_emp_left _).symm, ⟨rfl, rfl⟩,
          hMeta, _, hc_M_upd, rfl, hMetaP, hbase0, updatedRaw, hMatchUpd, rfl⟩

/-- Soundness of C11 `memset(dst, c, n)`. -/
theorem extValid_memset
    (bd dsz : Nat) (doff : Int) (dstOld : List (Option UInt8)) (M : IProp Heaplet)
    (hM : ∀ hm, M hm → c99WritableBlock bd dsz hm) :
    (c99Logic LibcRel.ExtStep).ExtValid "memset"
      (memsetSummary (c99Logic LibcRel.ExtStep) bd dsz doff dstOld M) := by
  refine ⟨by decide, c99SigTblKept_of_not_sig (by decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  dsimp only [memsetSummary, c99Logic] at hpre
  rcases hpre with ⟨hP, hRest, _, heqP, ⟨⟨dlo, dhi, c, rfl, hnLt, hdoff, hdlo, hdhi, hdsz⟩, rfl⟩,
    ⟨hMeta, hDst, hcMD, heqR, hMetaP, ⟨_, dstRaw, ⟨hdrLen, _⟩, hDstEq⟩⟩⟩
  change h = Heaplet.op Heaplet.empty hRest at heqP
  rw [Heaplet.op_emp_left] at heqP
  change hDst = Heaplet.ofBytesOnly bd doff.toNat dstRaw at hDstEq
  change hRest = Heaplet.op hMeta hDst at heqR
  subst heqP heqR hDstEq
  obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := mapM_triple_inv hmap
  obtain ⟨od, sd, rfl, hod, hsdlo, hsdhi⟩ := toAbsVal_ptr_inv hv0
  obtain ⟨bvc, rfl, hbvc⟩ := toAbsVal_i32_inv hv1
  obtain ⟨bvn, rfl, hbvn⟩ := toAbsVal_u64_inv hv2
  have hbvnEq : bvn = BitVec.ofNat 64 dstOld.length := bv64_eq_ofNat (by omega) hbvn
  subst hbvnEq hod hsdlo hsdhi
  have hbvcEq : BitVec.ofInt 32 c = bvc := by
    rw [← hbvc, BitVec.ofInt_toInt]
  have ⟨hc_DF, hc_M_DF⟩ := Heaplet.compat_assoc hMeta (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) F hcMD hcf
  have hholdsM : Heaplet.Holds globals m (Heaplet.op hMeta (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) F)) := by
    rwa [← Heaplet.op_assoc hMeta _ F hcMD hcf]
  obtain ⟨blkD, hblkD, hbSzD, hblkDRw, hblkDRo⟩ := holds_of_c99WritableBlock hholdsM (hM hMeta hMetaP)
  have hcMF : Heaplet.compat hMeta F :=
    (Heaplet.compat_assoc _ hMeta F (Heaplet.compat_symm _ _ hcMD) (by rwa [Heaplet.op_comm hMeta _ hcMD] at hcf)).1
  have hc_Dst_MF : Heaplet.compat (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.op hMeta F) :=
    (Heaplet.compat_assoc _ hMeta F (Heaplet.compat_symm _ _ hcMD) (by rwa [Heaplet.op_comm hMeta _ hcMD] at hcf)).2
  have hholdsDst : Heaplet.Holds globals m (Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.op hMeta F)) := by
    have heqH : Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw) (Heaplet.op hMeta F) =
        Heaplet.op (Heaplet.op hMeta (Heaplet.ofBytesOnly bd od.toInt.toNat dstRaw)) F := by
      rw [← Heaplet.op_assoc _ hMeta F (Heaplet.compat_symm _ _ hcMD) (by rwa [Heaplet.op_comm hMeta _ hcMD] at hcf),
          Heaplet.op_comm _ hMeta (Heaplet.compat_symm _ _ hcMD)]
    rwa [heqH]
  let fillByte : UInt8 := UInt8.ofNat (bvc.toNat % 256)
  let newRaw : List MemByte := List.replicate dstOld.length (.byte fillByte)
  have hodEq : od = Int64.ofInt od.toInt.toNat := int64_eq_ofInt_toNat' hdoff
  obtain ⟨m', hwr, hc_new_MF, hholdsNew, hsdEq, hpresRo⟩ :=
    Heaplet.writeBytes_ofBytesOnly (oldBs := dstRaw) (newBs := newRaw) hblkD hblkDRw hblkDRo hc_Dst_MF hholdsDst
      (by simp [newRaw, hdrLen]) hdlo (by simp [newRaw]; exact hdhi) (by omega)
  have hwr' : m.writeBytes bd od sd newRaw = some m' := by rw [hodEq]; exact hwr
  have hpreOk : LibcRel.ExtPre "memset" [.ptr bd od sd, .int .i32 bvc, .int .u64 (BitVec.ofNat 64 dstOld.length)] m os :=
    ⟨⟨.ptr bd od sd, m', os, .memStr (.memset_ok bd od sd bvc dstOld.length m m' os hwr')⟩, trivial⟩
  refine ⟨⟨.ok (.ptr bd od sd) m' os, hpreOk, .memStr (.memset_ok bd od sd bvc dstOld.length m m' os hwr')⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
  | ok rv mOut osOut =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("memset" : String) = fn at hok
    generalize hargs : ([Val.ptr bd od sd, Val.int .i32 bvc, Val.int .u64 (BitVec.ofNat 64 dstOld.length)] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | posixFd hp => cases hp <;> simp at hfn
    | memStr hm =>
      cases hm <;> first | (simp at hfn; done) | skip
      case memset_zero_c2y =>
        rename_i dst' c' _
        injection hargs with hd' htl1
        injection htl1 with hc' htl2
        injection htl2 with hn' _
        injection hn' with _ hbv0
        subst hd'
        have hlen0 : dstOld.length = 0 := by
          have h0 := congrArg BitVec.toNat hbv0
          change (BitVec.ofNat 64 dstOld.length).toNat = (0 : BitVec 64).toNat at h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstOld.length < 2 ^ 64)] at h0
          exact h0
        have hdrNil : dstRaw = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hdrNil
        refine ⟨.ptr bd od sd, .ptr bd od.toInt sd.lo sd.hi,
          Heaplet.op hMeta (Heaplet.ofBytesOnly bd od.toInt.toNat []),
          m, os, rfl, rfl, ?_, hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩
        refine ⟨Heaplet.empty, _, Heaplet.compat_emp_left _, (Heaplet.op_emp_left _).symm, ⟨rfl, rfl⟩,
          hMeta, _, hcMD, rfl, hMetaP, hdoff, [], ⟨by simp [hlen0], fun i hi => by simp [hlen0] at hi⟩, rfl⟩
      case memset_ok =>
        rename_i bd' od' sd' c' n' hwr2
        injection hargs with hd' htl1
        injection htl1 with hc' htl2
        injection htl2 with hn' _
        injection hd' with hb1 ho1 hs1
        injection hc' with _ hbc1
        injection hn' with _ hbv'
        subst hb1 ho1 hs1 hbc1
        have hn'Lt : n' < 2 ^ 63 := by
          have := writeBytes_len_lt hwr2
          simpa only [List.length_replicate] using this
        have hnEq : n' = dstOld.length := nat_eq_of_bv64_eq hn'Lt hnLt hbv'.symm
        subst hnEq
        rw [hwr'] at hwr2; cases hwr2
        have hc_M_new : Heaplet.compat hMeta (Heaplet.ofBytesOnly bd od.toInt.toNat newRaw) := by
          have h1 := Heaplet.compat_symm _ _ hc_new_MF
          rw [Heaplet.op_comm hMeta F hcMF] at h1
          exact (Heaplet.compat_assoc F hMeta _ (Heaplet.compat_symm _ _ hcMF) h1).1
        have hc_Mnew_F : Heaplet.compat (Heaplet.op hMeta (Heaplet.ofBytesOnly bd od.toInt.toNat newRaw)) F := by
          have h1 := Heaplet.compat_symm _ _ hc_new_MF
          rw [Heaplet.op_comm hMeta F hcMF] at h1
          exact Heaplet.compat_symm _ _ (Heaplet.compat_assoc F hMeta _ (Heaplet.compat_symm _ _ hcMF) h1).2
        have hholdsOut : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op hMeta (Heaplet.ofBytesOnly bd od.toInt.toNat newRaw)) F) := by
          have heqH : Heaplet.op (Heaplet.op hMeta (Heaplet.ofBytesOnly bd od.toInt.toNat newRaw)) F =
              Heaplet.op (Heaplet.ofBytesOnly bd od.toInt.toNat newRaw) (Heaplet.op hMeta F) := by
            rw [Heaplet.op_comm hMeta _ hc_M_new,
                Heaplet.op_assoc _ hMeta F (Heaplet.compat_symm _ _ hc_M_new) (by rwa [Heaplet.op_comm hMeta _ hc_M_new] at hc_Mnew_F)]
          rwa [heqH]
        have hnbEq : m'.nextBlock = m.nextBlock := Heaplet.writeBytes_nextBlock hwr
        refine ⟨.ptr bd od sd, .ptr bd od.toInt sd.lo sd.hi,
          Heaplet.op hMeta (Heaplet.ofBytesOnly bd od.toInt.toNat newRaw),
          m', os, rfl, rfl, ?_, hc_Mnew_F, hholdsOut, hsdEq, by rw [hnbEq]; exact Nat.le_refl _, hpresRo, rfl⟩
        refine ⟨Heaplet.empty, _, Heaplet.compat_emp_left _, (Heaplet.op_emp_left _).symm, ⟨rfl, rfl⟩,
          hMeta, _, hc_M_new, rfl, hMetaP, hdoff, newRaw, ?_, rfl⟩
        rw [hbvcEq]
        refine ⟨by simp [newRaw], fun i hi => ?_⟩
        simp only [List.length_replicate] at hi
        simp [newRaw, fillByte, hi]

private theorem raw_eq_of_cstr_bytesMatch {str : List UInt8} {raw : List MemByte}
    (hm : bytesMatch (str.map some ++ [some 0]) raw) :
    raw = (str ++ [0]).map MemByte.byte := by
  rcases hm with ⟨hlen, hmatch⟩
  apply List.ext_getElem (by simpa using hlen)
  intro i hi1 hi2
  have hiMap : i < (str.map some ++ [some 0]).length := by simp at hi2 ⊢; omega
  have hmi := hmatch i hiMap
  by_cases hlt : i < str.length
  · have hltM : i < (str.map some).length := by simp [hlt]
    rw [List.getElem_append_left hltM, List.getElem_map] at hmi
    dsimp only at hmi
    rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hmi
    rw [hmi, List.getElem_map, List.getElem_append_left hlt]
  · have hiEq : i = str.length := by simp at hi2; omega
    subst hiEq
    have hgeM : (str.map some).length ≤ str.length := by simp
    rw [List.getElem_append_right hgeM] at hmi
    simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero] at hmi
    rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hmi
    rw [hmi, List.getElem_map, List.getElem_append_right (Nat.le_refl _)]
    simp

private theorem allConcreteBytes_go_map_byte (acc bs : List UInt8) :
    Libc.allConcreteBytes.go acc (bs.map MemByte.byte) = some (acc.reverse ++ bs) := by
  induction bs generalizing acc with
  | nil => simp [Libc.allConcreteBytes.go]
  | cons b rest ih =>
    simp [Libc.allConcreteBytes.go, ih, List.reverse_cons, List.append_assoc]

private theorem allConcreteBytes_map_byte (bs : List UInt8) :
    Libc.allConcreteBytes (bs.map MemByte.byte) = some bs := by
  simpa [Libc.allConcreteBytes] using allConcreteBytes_go_map_byte [] bs

private theorem strlenAt_of_cstr_slice {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet}
    {b sz : Nat} {o : Int64} {sub : SubObj} {str : List UInt8}
    (hholds : Heaplet.Holds globals m (Heaplet.op h F))
    (hRead : c99ReadableBlock b sz h)
    (hSl : (@IProp.sep Heaplet _ (c99ByteSlice b o.toInt (str.map some ++ [some 0])) (fun _ => True)) h)
    (hNoNul : str.all (· != 0) = true)
    (hoff : 0 ≤ o.toInt) (hlo : sub.lo ≤ o.toInt.toNat)
    (hhi : o.toInt.toNat + str.length + 1 ≤ sub.hi) (hsz : sub.hi ≤ sz) :
    m.strlenAt b o sub = some str.length ∧
    m.readBytes b o sub (str.length + 1) = some ((str ++ [0]).map MemByte.byte) := by
  obtain ⟨blk, hblk, hbSz⟩ := holds_of_c99ReadableBlock hholds hRead
  rcases hSl with ⟨h1, h2, _, heq, ⟨_, raw, hmatch, rfl⟩, _⟩
  have hrawEq : raw = (str ++ [0]).map MemByte.byte := raw_eq_of_cstr_bytesMatch hmatch
  subst hrawEq
  change h = Heaplet.op (Heaplet.ofBytesOnly b o.toInt.toNat ((str ++ [0]).map MemByte.byte)) h2 at heq
  subst heq
  let rawBytes := (str ++ [0]).map MemByte.byte
  have hrawLen : rawBytes.length = str.length + 1 := by simp [rawBytes]
  have hblkByte : ∀ j (hj : j < str.length + 1),
      blk.bytes (o.toInt.toNat + j) = rawBytes[j]'(by omega) := by
    intro j hj
    have hget : (Heaplet.op (Heaplet.op (Heaplet.ofBytesOnly b o.toInt.toNat rawBytes) h2) F).bytes
        (b, o.toInt.toNat + j) = some (rawBytes[j]'(by omega)) := by
      have h1 : (Heaplet.ofBytesOnly b o.toInt.toNat rawBytes).bytes (b, o.toInt.toNat + j) =
          some (rawBytes[j]'(by omega)) := by
        dsimp only [Heaplet.ofBytesOnly]
        simp only [beq_self_eq_true, Nat.le_add_right,
          Nat.add_lt_add_left (by omega : j < rawBytes.length), and_self, ↓reduceIte,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega : j < rawBytes.length)]
      change Heaplet.optOp (Heaplet.optOp ((Heaplet.ofBytesOnly b o.toInt.toNat rawBytes).bytes (b, o.toInt.toNat + j)) _) _ = _
      rw [h1]; rfl
    obtain ⟨blk2, hblk2, _, hby⟩ := hholds.2.1 b (o.toInt.toNat + j) _ hget
    rw [hblk] at hblk2; cases hblk2
    exact hby
  have hguardStrlen : (decide (0 ≤ o.toInt) &&
      decide (sub.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ sub.hi ∧ sub.hi ≤ blk.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hoff, hlo, by omega, by omega⟩
  have hgo : ∀ k (hk : k ≤ str.length),
      Mem.strlenAt.go sub blk o.toInt.toNat (o.toInt.toNat + (str.length - k)) = some str.length := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      unfold Mem.strlenAt.go
      have hlt : o.toInt.toNat + str.length < sub.hi := by omega
      simp only [hlt, ↓reduceDIte]
      have hnul : blk.bytes (o.toInt.toNat + str.length) = .byte 0 := by
        have hb := hblkByte str.length (by omega)
        rw [hb]
        simp [rawBytes]
      rw [hnul]
      simp
    | succ k ih =>
      intro hk
      unfold Mem.strlenAt.go
      have hlt : o.toInt.toNat + (str.length - (k + 1)) < sub.hi := by omega
      simp only [hlt, ↓reduceDIte]
      have hidx : str.length - (k + 1) < str.length := by omega
      have hby : blk.bytes (o.toInt.toNat + (str.length - (k + 1))) =
          .byte (str[str.length - (k + 1)]'hidx) := by
        have hb := hblkByte (str.length - (k + 1)) (by omega)
        rw [hb]
        simp only [rawBytes, List.getElem_map, List.getElem_append_left hidx]
      have hne0 : str[str.length - (k + 1)]'hidx ≠ 0 := by
        have hall := List.all_eq_true.mp hNoNul _ (List.getElem_mem hidx)
        simpa using hall
      rw [hby]
      have hstep : o.toInt.toNat + (str.length - (k + 1)) + 1 = o.toInt.toNat + (str.length - k) := by omega
      cases hval : str[str.length - (k + 1)]'hidx with
      | ofBitVec val =>
        have hvalNe0 : UInt8.ofBitVec val ≠ 0 := by rwa [← hval]
        split
        · rename_i heq0; exact False.elim (hvalNe0 (by injection heq0))
        · rw [hstep]; exact ih (by omega)
        · rename_i hne; exact False.elim (hne _ rfl)
  have hstrlen : m.strlenAt b o sub = some str.length := by
    unfold Mem.strlenAt
    simp only [hblk, bind, Option.bind, guard, pure, Pure.pure, hguardStrlen, ↓reduceIte]
    have h0 := hgo str.length (Nat.le_refl _)
    simpa using h0
  have hread : m.readBytes b o sub (str.length + 1) = some rawBytes := by
    unfold Mem.readBytes
    have hin : Mem.inSubBounds blk sub o (str.length + 1) = true := by
      simp only [Mem.inSubBounds, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hoff, hlo, hhi, by omega⟩
    simp only [hblk, bind, Option.bind, guard, pure, Pure.pure, hin, ↓reduceIte, Option.some.injEq]
    apply List.ext_getElem (by simp [rawBytes])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact hblkByte i (by simpa using hi1)
  exact ⟨hstrlen, hread⟩

private theorem cmpBytes_toInt_eq : ∀ s1 s2 : List UInt8,
    (Libc.cmpBytes s1 s2).toInt = cmpBytesPure s1 s2
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    unfold Libc.cmpBytes cmpBytesPure
    split
    · exact cmpBytes_toInt_eq xs ys
    · split <;> rfl

/-- Soundness of C11 `strlen(s)`. -/
theorem extValid_strlen
    (b sz : Nat) (off : Int) (str : List UInt8) (P : IProp Heaplet)
    (hP : ∀ h, P h → c99ReadableBlock b sz h ∧
      (@IProp.sep Heaplet _ (c99ByteSlice b off (str.map some ++ [some 0])) (fun _ => True)) h) :
    (c99Logic LibcRel.ExtStep).ExtValid "strlen"
      (strlenSummary (c99Logic LibcRel.ExtStep) b sz off str P) := by
  refine ⟨by decide, c99SigTblKept_of_not_sig (by decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  dsimp only [strlenSummary, c99Logic] at hpre
  rcases hpre with ⟨hPure, hBody, _, heq, ⟨⟨lo, hi, rfl, hNoNul, hlenLt, hoff, hlo, hhi, hsz⟩, rfl⟩, hPBody⟩
  change h = Heaplet.op Heaplet.empty hBody at heq
  rw [Heaplet.op_emp_left] at heq
  subst heq
  obtain ⟨v0, rfl, hv0⟩ := mapM_singleton_inv hmap
  obtain ⟨o, sub, rfl, ho, hslo, hshi⟩ := toAbsVal_ptr_inv hv0
  subst ho hslo hshi
  obtain ⟨hRead, hSl⟩ := hP h hPBody
  obtain ⟨hlen, _⟩ := strlenAt_of_cstr_slice hholds hRead hSl hNoNul hoff hlo hhi hsz
  have hpreOk : LibcRel.ExtPre "strlen" [.ptr b o sub] m os :=
    ⟨⟨.int .u64 (BitVec.ofNat 64 str.length), m, os, .memStr (.strlen_ok b o sub str.length m os hlen)⟩, trivial⟩
  refine ⟨⟨.ok (.int .u64 (BitVec.ofNat 64 str.length)) m os, hpreOk, .memStr (.strlen_ok b o sub str.length m os hlen)⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
  | ok rv m' os' =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("strlen" : String) = fn at hok
    generalize hargs : ([Val.ptr b o sub] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | posixFd hp => cases hp <;> simp at hfn
    | memStr hm =>
      cases hm <;> first | (simp at hfn; done) | skip
      case strlen_ok =>
        rename_i b' o' sub' len' hlen'
        injection hargs with hv _; injection hv with hb' ho' hs'
        subst hb' ho' hs'
        rw [hlen] at hlen'; cases hlen'
        have htoU64 : toAbsVal (.int .u64 (BitVec.ofNat 64 str.length)) = some (.int .u64 str.length) := by
          simp only [toAbsVal, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            AbsVal.int.injEq, true_and]
          change ((BitVec.ofNat 64 str.length).toNat : Int) = (str.length : Int)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : str.length < 2 ^ 64)]
        exact ⟨.int .u64 (BitVec.ofNat 64 str.length), .int .u64 str.length, h, m, os, rfl, htoU64,
          ⟨Heaplet.empty, h, Heaplet.compat_emp_left h, (Heaplet.op_emp_left h).symm, ⟨rfl, rfl⟩, hPBody⟩,
          hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩

/-- Soundness of C11 `strcmp(s1, s2)`. -/
theorem extValid_strcmp
    (b1 b2 sz1 sz2 : Nat) (off1 off2 : Int) (s1 s2 : List UInt8) (P : IProp Heaplet)
    (hP : ∀ h, P h → c99ReadableBlock b1 sz1 h ∧ c99ReadableBlock b2 sz2 h ∧
      (@IProp.sep Heaplet _ (c99ByteSlice b1 off1 (s1.map some ++ [some 0])) (fun _ => True)) h ∧
      (@IProp.sep Heaplet _ (c99ByteSlice b2 off2 (s2.map some ++ [some 0])) (fun _ => True)) h) :
    (c99Logic LibcRel.ExtStep).ExtValid "strcmp"
      (strcmpSummary (c99Logic LibcRel.ExtStep) b1 b2 sz1 sz2 off1 off2 s1 s2 P) := by
  refine ⟨by decide, c99SigTblKept_of_not_sig (by decide), ?_⟩
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  dsimp only [strcmpSummary, c99Logic] at hpre
  rcases hpre with ⟨hPure, hBody, _, heq,
    ⟨⟨lo1, hi1, lo2, hi2, rfl, hNo1, hNo2, _, _, hoff1, hlo1, hhi1, hsz1, hoff2, hlo2, hhi2, hsz2⟩, rfl⟩, hPBody⟩
  change h = Heaplet.op Heaplet.empty hBody at heq
  rw [Heaplet.op_emp_left] at heq
  subst heq
  obtain ⟨v0, v1, rfl, hv0, hv1⟩ := mapM_pair_inv hmap
  obtain ⟨o1, sub1, rfl, ho1, hslo1, hshi1⟩ := toAbsVal_ptr_inv hv0
  obtain ⟨o2, sub2, rfl, ho2, hslo2, hshi2⟩ := toAbsVal_ptr_inv hv1
  subst ho1 hslo1 hshi1 ho2 hslo2 hshi2
  obtain ⟨hRead1, hRead2, hSl1, hSl2⟩ := hP h hPBody
  obtain ⟨hlen1, hrd1⟩ := strlenAt_of_cstr_slice hholds hRead1 hSl1 hNo1 hoff1 hlo1 hhi1 hsz1
  obtain ⟨hlen2, hrd2⟩ := strlenAt_of_cstr_slice hholds hRead2 hSl2 hNo2 hoff2 hlo2 hhi2 hsz2
  have hconc1 : Libc.allConcreteBytes ((s1 ++ [0]).map MemByte.byte) = some (s1 ++ [0]) :=
    allConcreteBytes_map_byte (s1 ++ [0])
  have hconc2 : Libc.allConcreteBytes ((s2 ++ [0]).map MemByte.byte) = some (s2 ++ [0]) :=
    allConcreteBytes_map_byte (s2 ++ [0])
  let c32 := Libc.cmpBytes (s1 ++ [0]) (s2 ++ [0])
  let bv0 : BitVec 32 := BitVec.ofInt 32 c32.toInt
  have hbv0ToInt : bv0.toInt = c32.toInt := by
    have hlo := Int32.le_toInt c32
    have hhi := Int32.toInt_lt c32
    dsimp only [bv0]; rw [BitVec.toInt_ofInt]
    change Int.bmod c32.toInt (2 ^ 32 : Nat) = c32.toInt
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsame0 : Libc.sameSign c32 bv0 := ⟨by rw [hbv0ToInt], by rw [hbv0ToInt]⟩
  have hpreOk : LibcRel.ExtPre "strcmp" [.ptr b1 o1 sub1, .ptr b2 o2 sub2] m os :=
    ⟨⟨.int .i32 bv0, m, os, .memStr (.strcmp_ok b1 b2 o1 o2 sub1 sub2 s1.length s2.length
      ((s1 ++ [0]).map MemByte.byte) ((s2 ++ [0]).map MemByte.byte) (s1 ++ [0]) (s2 ++ [0]) bv0 m os
      ⟨hlen1, hrd1, hconc1⟩ ⟨hlen2, hrd2, hconc2⟩ hsame0)⟩, trivial⟩
  refine ⟨⟨.ok (.int .i32 bv0) m os, hpreOk, .memStr (.strcmp_ok b1 b2 o1 o2 sub1 sub2 s1.length s2.length
      ((s1 ++ [0]).map MemByte.byte) ((s2 ++ [0]).map MemByte.byte) (s1 ++ [0]) (s2 ++ [0]) bv0 m os
      ⟨hlen1, hrd1, hconc1⟩ ⟨hlen2, hrd2, hconc2⟩ hsame0)⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | exit _ _ _ | callFn _ _ _ _ _ => exact False.elim hout
  | ok rv m' os' =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("strcmp" : String) = fn at hok
    generalize hargs : ([Val.ptr b1 o1 sub1, Val.ptr b2 o2 sub2] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | posixFd hp => cases hp <;> simp at hfn
    | memStr hm =>
      cases hm <;> first | (simp at hfn; done) | skip
      case strcmp_ok =>
        rename_i b1' b2' o1' o2' s1' s2' l1' l2' r1' r2' bs1' bs2' ret' hsame' h1' h2'
        injection hargs with hv0' htl
        injection htl with hv1' _
        injection hv0' with hb1 ho1' hs1'
        injection hv1' with hb2 ho2' hs2'
        subst hb1 ho1' hs1' hb2 ho2' hs2'
        rw [hlen1] at h1'; cases h1'.1
        rw [hrd1] at h1'; cases h1'.2.1
        rw [hconc1] at h1'; cases h1'.2.2
        rw [hlen2] at h2'; cases h2'.1
        rw [hrd2] at h2'; cases h2'.2.1
        rw [hconc2] at h2'; cases h2'.2.2
        have hloR : IntKind.i32.minVal ≤ ret'.toInt := by
          have := @BitVec.le_toInt 32 ret'
          simp only [IntKind.minVal, IntKind.signed, IntKind.bits, ↓reduceIte]; omega
        have hhiR : ret'.toInt ≤ IntKind.i32.maxVal := by
          have := @BitVec.toInt_lt 32 ret'
          simp only [IntKind.maxVal, IntKind.signed, IntKind.bits, ↓reduceIte]; omega
        have hcmp := cmpBytes_toInt_eq (s1 ++ [0]) (s2 ++ [0])
        refine ⟨.int .i32 ret', .int .i32 ret'.toInt, h, m, os, rfl, rfl,
          ⟨Heaplet.empty, h, Heaplet.compat_emp_left h, (Heaplet.op_emp_left h).symm,
            ⟨⟨ret'.toInt, rfl, hloR, hhiR, by rw [← hcmp]; exact hsame'.1, by rw [← hcmp]; exact hsame'.2⟩, rfl⟩,
            hPBody⟩,
          hcf, hholds, rfl, Nat.le_refl _, fun _ _ hro => hro, rfl⟩

/-! ## Transfer to the Executable Model `Libc.call` -/

/-- A summary proved against the relational view holds for the outcomes of `Libc.call`. -/
private theorem transfer {name : String} {S : FnSummary Heaplet}
    (hname : name ∈ LibcRel.refinedNames) (h : c99ExtValid LibcRel.ExtStep name S) :
    c99ExtValid (extRel Libc.call) name S := by
  refine ⟨h.1, fun hs sargs aargs hp m os rv m' os' hmap hpre hout hempty => ?_, ?_⟩
  · obtain ⟨o, ho⟩ := hout
    exact h.2.1 hs sargs aargs hp m os rv m' os' hmap hpre (ho ▸ LibcRel.call_refines o sargs m os hname) hempty
  intro globals sargs aargs hp F m os hmap hpre hcf hholds
  obtain ⟨_, hall⟩ := h.2.2 globals sargs aargs hp F m os hmap hpre hcf hholds
  refine ⟨⟨_, ⟨{}, rfl⟩⟩, fun out hout => ?_⟩
  obtain ⟨o, rfl⟩ := hout
  exact hall _ (LibcRel.call_refines o sargs m os hname)

/-- Soundness of `fcntl(fd, F_GETFD)` against `Libc.call`. -/
theorem libcValid_fcntl_getfd :
    (c99Logic (extRel Libc.call)).ExtValid "fcntl" (fcntlGetfdSummary (c99Logic (extRel Libc.call))) :=
  transfer (by decide) (extValid_fcntl_getfd)

/-- Soundness of 2-argument `open` on a static string literal against `Libc.call`. -/
theorem libcValid_open_cstr :
    (c99Logic (extRel Libc.call)).ExtValid "open" (openRoCStrSummary (c99Logic (extRel Libc.call))) :=
  transfer (by decide) (extValid_open_cstr)

/-- Soundness of `signal(signum, SIG_IGN)` against `Libc.call`. -/
theorem libcValid_signal_ign :
    (c99Logic (extRel Libc.call)).ExtValid "signal" (signalIgnSummary (c99Logic (extRel Libc.call))) :=
  transfer (by decide) (extValid_signal_ign)

/-- Bundled soundness of C11 heap allocator summaries against `Libc.call`. -/
theorem c99AllocAxioms : AllocAxioms (c99Logic (extRel Libc.call)) where
  hMalloc := transfer (by decide) (extValid_malloc)
  hCalloc := transfer (by decide) (extValid_calloc)
  hFree := fun sz bs => transfer (by decide) (extValid_free sz bs)
  hRealloc := fun oldSz oldBs => transfer (by decide) (extValid_realloc oldSz oldBs)

/-- Bundled soundness of C11 memory/string summaries against `Libc.call`. -/
theorem c99MemStrAxioms : MemStrAxioms (c99Logic (extRel Libc.call)) where
  hMemcpy := fun bd bs dsz ssz doff soff dstOld srcBs M hM =>
    transfer (by decide) (extValid_memcpy bd bs dsz ssz doff soff dstOld srcBs M hM)
  hMemmove := fun b sz baseOff fullBs M dstOff srcOff n hM =>
    transfer (by decide) (extValid_memmove b sz baseOff fullBs M dstOff srcOff n hM)
  hMemmoveDisjoint := fun bd bs dsz ssz doff soff dstOld srcBs M hM =>
    transfer (by decide) (extValid_memmove_disjoint bd bs dsz ssz doff soff dstOld srcBs M hM)
  hMemset := fun bd dsz doff dstOld M hM => transfer (by decide) (extValid_memset bd dsz doff dstOld M hM)
  hStrlen := fun b sz off str P hP => transfer (by decide) (extValid_strlen b sz off str P hP)
  hStrcmp := fun b1 b2 sz1 sz2 off1 off2 s1 s2 P hP =>
    transfer (by decide) (extValid_strcmp b1 b2 sz1 sz2 off1 off2 s1 s2 P hP)

private theorem extValidExit_exit_like (name : String)
    (hcall : ∀ o bv m os, Libc.call o name [.int .i32 bv] m os = .exit bv.toInt m os)
    (hnva : isVaBuiltin name = false) :
    c99ExtValidExit (extRel Libc.call) name [.int .i32] .void false (exitPre (c99Logic (extRel Libc.call))) := by
  refine ⟨hnva, ?_⟩
  intro _ sargs aargs _ _ m os hmap ⟨⟨c, heq⟩, _⟩ _ _
  subst heq
  cases sargs with
  | nil => simp [List.mapM_nil] at hmap
  | cons v rest =>
    cases rest with
    | cons v2 rest2 =>
      simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at hmap
      cases h1 : toAbsVal v <;> simp [h1] at hmap
      cases h2 : toAbsVal v2 <;> simp [h2] at hmap
      cases h3 : List.mapM toAbsVal rest2 <;> simp [h3] at hmap
    | nil =>
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, pure, Pure.pure] at hmap
      cases v <;> simp [toAbsVal] at hmap
      rcases hmap with ⟨rfl, _⟩
      refine ⟨⟨_, ⟨{}, rfl⟩⟩, ?_⟩
      rintro out ⟨o, rfl⟩
      exact ⟨_, m, os, hcall o _ m os⟩

/-- Bundled soundness of noreturn process termination calls (`abort`, `exit`, `_exit`, `_Exit`) against `Libc.call`. -/
theorem c99ExitAxioms : ExitAxioms (c99Logic (extRel Libc.call)) where
  hAbort := by
    refine ⟨rfl, ?_⟩
    intro _ sargs aargs _ _ m os hmap ⟨heq, _⟩ _ _
    subst heq
    cases sargs with
    | cons v rest =>
      simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at hmap
      cases h1 : toAbsVal v <;> simp [h1] at hmap
      cases h2 : List.mapM toAbsVal rest <;> simp [h2] at hmap
    | nil =>
      refine ⟨⟨_, ⟨{}, rfl⟩⟩, ?_⟩
      rintro out ⟨o, rfl⟩
      exact ⟨Libc.abortStatus, m, os, rfl⟩
  hExit := extValidExit_exit_like "exit" (fun _ _ _ _ => rfl) rfl
  h_exit := extValidExit_exit_like "_exit" (fun _ _ _ _ => rfl) rfl
  h_Exit := extValidExit_exit_like "_Exit" (fun _ _ _ _ => rfl) rfl

end Logic.Soundness
