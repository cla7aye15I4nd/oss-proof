import Logic.Interface.LibcAxioms
import Logic.Soundness.Adequacy
import Libc

/-!
# Local Soundness of POSIX / libc Summaries (`Logic.Soundness.LibcSound`)

Proves `(c99Logic pol Libc.ExtStep).ExtValid` for each abstract libc/POSIX summary
exported by `Logic.Interface.LibcAxioms`.
-/

namespace Logic.Soundness

open Core Semantics Logic.Interface Logic.Interface.Libc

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
  | void | bool _ | flt _ | ptr _ _ _ | fnPtr _ _ | null | undef =>
    simp [toAbsVal] at h

private theorem toAbsVal_ptr_inv {v : Val} {b : Nat} {off : Int} {lo hi : Nat}
    (h : toAbsVal v = some (.ptr b off lo hi)) :
    ∃ (o : Int64) (s : SubObj), v = .ptr b o s ∧ o.toInt = off ∧ s.lo = lo ∧ s.hi = hi := by
  cases v with
  | ptr b' o s =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨o, s, rfl, rfl, rfl, rfl⟩
  | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef =>
    simp [toAbsVal] at h

private theorem toAbsVal_fnPtr_inv {v : Val} {sym : SymRef} {sig : CTy}
    (h : toAbsVal v = some (.fnPtr sym sig)) :
    v = .fnPtr sym sig := by
  cases v with
  | fnPtr sym' sig' =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.fnPtr.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | void | bool _ | int _ _ | flt _ | ptr _ _ _ | null | undef =>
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
theorem extValid_fcntl_getfd (pol : SemPolicy) :
    (c99Logic pol Libc.ExtStep).ExtValid "fcntl" (fcntlGetfdSummary (c99Logic pol Libc.ExtStep)) := by
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  rcases hpre with ⟨⟨fd, rfl⟩, rfl⟩
  obtain ⟨v0, v1, rfl, hv0, hv1⟩ := mapM_pair_inv hmap
  obtain ⟨fdBv, rfl, _⟩ := toAbsVal_i32_inv hv0
  obtain ⟨cmdBv, rfl, hcmd1⟩ := toAbsVal_i32_inv hv1
  have hcmdEq : cmdBv = 1 := bv32_eq_one_of_toInt hcmd1
  subst hcmdEq
  have hpreOk : Libc.ExtPre pol "fcntl" [.int .i32 fdBv, .int .i32 1] m os :=
    ⟨⟨.int .i32 0, m, os, .posixFd (Libc.PosixFdOk.fcntl_getfd_ok fdBv 0 m os (Or.inr (by decide)))⟩, trivial⟩
  refine ⟨⟨.ok (.int .i32 0) m os, hpreOk, .posixFd (Libc.PosixFdOk.fcntl_getfd_ok fdBv 0 m os (Or.inr (by decide)))⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | ok rv m' os' =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("fcntl" : String) = fn at hok
    generalize hargs : ([Val.int .i32 fdBv, Val.int .i32 1] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | memStr hm => cases hm <;> simp at hfn
    | builtins hb =>
      cases hb <;> first | (simp at hfn; done) | (subst hfn; simp_all; done)
    | posixFd hp =>
      cases hp <;> first | (simp at hfn; done) | (subst hfn; simp_all; done) | skip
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
          hcf, hholds, rfl, fun _ _ hro => hro⟩
        rw [hbvToInt]
        rcases hres with rfl | hge
        · exact Or.inl (by decide)
        · have hhi := Int32.toInt_lt res
          exact Or.inr ⟨hge, by simp [IntKind.maxVal, IntKind.signed, IntKind.bits]; omega⟩

/-- Soundness of 2-argument `open(path, flags)` on any static `.rodata` string literal
(with `O_CREAT` and `O_TMPFILE` clear so no 3rd `mode_t` argument is required). -/
theorem extValid_open_cstr (pol : SemPolicy) :
    (c99Logic pol Libc.ExtStep).ExtValid "open" (openRoCStrSummary (c99Logic pol Libc.ExtStep)) := by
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
  have hpreOk : Libc.ExtPre pol "open" [Val.ptr b 0 (Mem.fullSubObj blk), Val.int .i32 flBv] m os :=
    ⟨⟨.int .i32 (BitVec.ofInt 32 (-1 : Int32).toInt), m, os,
      .posixFd (Libc.PosixFdOk.open_ok b 0 (Mem.fullSubObj blk) plen flBv [] (-1) m os hlen (Or.inl rfl))⟩,
     fun hm => by rw [hnoMode] at hm; cases hm⟩
  refine ⟨⟨.ok (.int .i32 (BitVec.ofInt 32 (-1 : Int32).toInt)) m os, hpreOk,
    .posixFd (Libc.PosixFdOk.open_ok b 0 (Mem.fullSubObj blk) plen flBv [] (-1) m os hlen (Or.inl rfl))⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | ok rv m' os' =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("open" : String) = fn at hok
    generalize hargs : ([Val.ptr b 0 (Mem.fullSubObj blk), Val.int .i32 flBv] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | memStr hm => cases hm <;> simp at hfn
    | builtins hb =>
      cases hb <;> first | (simp at hfn; done) | (subst hfn; simp_all; done)
    | posixFd hp =>
      cases hp <;> first | (simp at hfn; done) | (subst hfn; simp_all; done) | skip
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
          hcf, hholds, rfl, fun _ _ hro' => hro'⟩

/-- Soundness of `signal(signum, SIG_IGN)`. -/
theorem extValid_signal_ign (pol : SemPolicy) :
    (c99Logic pol Libc.ExtStep).ExtValid "signal" (signalIgnSummary (c99Logic pol Libc.ExtStep)) := by
  intro globals sargs aargs h F m os hmap hpre hcf hholds
  rcases hpre with ⟨⟨signum, sig, rfl, hsig⟩, rfl⟩
  obtain ⟨v0, v1, rfl, hv0, hv1⟩ := mapM_pair_inv hmap
  obtain ⟨sigBv, rfl, _⟩ := toAbsVal_i32_inv hv0
  have hv1Eq : v1 = .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig := toAbsVal_fnPtr_inv hv1
  subst hv1Eq
  have hpreOk : Libc.ExtPre pol "signal" [.int .i32 sigBv, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] m os :=
    ⟨⟨.null, m, os, .posixFd (Libc.PosixFdOk.signal_ign_ok sigBv sig .null m os hsig (Or.inl rfl))⟩, trivial⟩
  refine ⟨⟨.ok .null m os, hpreOk, .posixFd (Libc.PosixFdOk.signal_ign_ok sigBv sig .null m os hsig (Or.inl rfl))⟩, ?_⟩
  intro out hout
  cases out with
  | ub => exact False.elim (hout hpreOk)
  | ok rv m' os' =>
    rcases hout with ⟨_, hok⟩
    generalize hfn : ("signal" : String) = fn at hok
    generalize hargs : ([Val.int .i32 sigBv, Val.fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] : List Val) = args at hok
    cases hok with
    | alloc ha => cases ha <;> simp at hfn
    | memStr hm => cases hm <;> simp at hfn
    | builtins hb =>
      cases hb <;> first | (simp at hfn; done) | (subst hfn; simp_all; done)
    | posixFd hp =>
      cases hp <;> first | (simp at hfn; done) | (subst hfn; simp_all; done) | skip
      case signal_ign_ok _ sig' hsig' hret =>
        rcases hret with rfl | ⟨sym', rfl⟩
        · exact ⟨.null, .null, Heaplet.empty, m, os, rfl, rfl, ⟨Or.inl rfl, rfl⟩,
            hcf, hholds, rfl, fun _ _ hro => hro⟩
        · exact ⟨.fnPtr sym' sig', .fnPtr sym' sig',
            Heaplet.empty, m, os, rfl, rfl, ⟨Or.inr ⟨sym', sig', rfl, hsig'⟩, rfl⟩,
            hcf, hholds, rfl, fun _ _ hro => hro⟩

/-- C23 §7.24.3.5p3: `realloc(non-null, 0)` violates `Libc.ExtPre` (is strictly UB).
Kernel-checked guard preventing any `ExtOk` constructor (including `BitVec.ofNat` wraparound)
from allowing glibc-unsound `realloc(p, 0)` to return `NULL` with `p` still live. -/
theorem realloc_nonnull_zero_not_extPre (pol : SemPolicy) (b : BlockId) (off : Int64) (sub : SubObj)
    (m : Mem) (os : OSState) :
    ¬ Libc.ExtPre pol "realloc" [.ptr b off sub, .int .u64 0] m os := by
  rintro ⟨⟨rv, m', os', hok⟩, _⟩
  generalize hfn : ("realloc" : String) = fn at hok
  generalize hargs : ([Val.ptr b off sub, Val.int .u64 0] : List Val) = args at hok
  cases hok with
  | memStr hm => cases hm <;> simp at hfn
  | posixFd hp => cases hp <;> simp at hfn
  | builtins hb =>
    cases hb <;> first | (simp at hfn; done) | (subst hfn; simp_all; done)
  | alloc ha =>
    cases ha <;> first | (simp at hfn; done) | skip
    case realloc_null_ok => simp at hargs
    case realloc_oom n hpos _ _ =>
      injection hargs with _ htl
      injection htl with hv
      injection hv with _ hbv
      exact hpos hbv.symm
    case realloc_ok _ _ n hpos hsz _ _ _ _ _ _ _ =>
      injection hargs with _ htl
      injection htl with hv
      injection hv with _ hbv
      have h0 : (BitVec.ofNat 64 n).toNat = 0 := by
        rw [← hbv]; rfl
      simp only [BitVec.toNat_ofNat] at h0
      have hlim : ptrDiffLimit = 2 ^ 63 := rfl
      omega

end Logic.Soundness
