import Libc
import Logic.Soundness.StepRel

/-!
# Relational View of `Libc.call` (`Logic.Soundness.LibcRel`)

Proof scaffolding, not trusted. The trusted libc/POSIX model is the executable function
`Libc.call`. This file states the modelled externals as inductive relations (`AllocOk`,
`MemStrOk`, `PosixFdOk`, composed into `ExtStep`), the form the summary proofs
in `LibcSound` invert, and proves that `Libc.call` produces only outcomes of that relation
(`call_refines`). It covers exactly the externals that have a logic summary (`refinedNames`).
-/

namespace Logic.Soundness.LibcRel

open Core Semantics Libc

/-- `v` is `NULL` or a live, in-bounds pointer (C2y N3322 zero-length operations). -/
def isLiveOrNull (m : Mem) (v : Val) : Prop :=
  v = .null ∨
  ∃ b o s blk, v = .ptr b o s ∧ m.blocks b = some blk ∧
    0 ≤ o.toInt ∧ s.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ s.hi ∧ s.hi ≤ blk.size

inductive AllocOk :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | malloc_null (n : Nat) (m : Mem) (os : OSState) :
      AllocOk "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os .null m os
  | malloc_ok (n : Nat) (hsz : n < ptrDiffLimit) (base : Nat) (hpos : 0 < base) (hba : base % 16 = 0)
      (m m' : Mem) (hdisj : m.disjointAddr base n = true) (bid : BlockId) (os : OSState)
      (halloc : m.alloc n 16 .rw .libcHeap base (fun _ => .undef) hsz (by decide) hpos hba hdisj = (bid, m')) :
      AllocOk "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m' os
  | calloc_null (k n : Nat) (m : Mem) (os : OSState) :
      AllocOk "calloc" [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] m os .null m os
  | calloc_ok (k n : Nat) (hsz : k * n < ptrDiffLimit) (base : Nat) (hpos : 0 < base) (hba : base % 16 = 0)
      (m m' : Mem) (hdisj : m.disjointAddr base (k * n) = true) (bid : BlockId) (os : OSState)
      (halloc : m.alloc (k * n) 16 .rw .libcHeap base (fun _ => .byte 0) hsz (by decide) hpos hba hdisj = (bid, m')) :
      AllocOk "calloc" [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bid 0 ⟨0, k * n, Nat.zero_le _⟩) m' os
  | free_null (m : Mem) (os : OSState) :
      AllocOk "free" [.null] m os .void m os
  | free_ok (b : BlockId) (sub : SubObj) (m m' : Mem) (os : OSState)
      (hfree : m.freeInDomain b .libcHeap = some m') :
      AllocOk "free" [.ptr b 0 sub] m os .void m' os
  | realloc_null_ok (n : Nat) (ret : Val) (m m' : Mem) (os os' : OSState)
      (hm : AllocOk "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os ret m' os') :
      AllocOk "realloc" [.null, .int .u64 (BitVec.ofNat 64 n)] m os ret m' os'
  | realloc_oom (b : BlockId) (sub : SubObj) (n : BitVec 64) (hpos : n ≠ 0) (blk : Block) (m : Mem) (os : OSState)
      (hblk : m.blocks b = some blk ∧ blk.domain = .libcHeap) :
      AllocOk "realloc" [.ptr b 0 sub, .int .u64 n] m os .null m os
  | realloc_ok (b bid : BlockId) (sub : SubObj) (n : Nat) (hpos : 0 < n) (hsz : n < ptrDiffLimit)
      (base : Nat) (hbpos : 0 < base) (hba : base % 16 = 0)
      (blk : Block) (m m1 m2 : Mem) (hdisj : m1.disjointAddr base n = true) (os : OSState)
      (hblk : m.blocks b = some blk ∧ blk.domain = .libcHeap)
      (hfr : m.freeInDomain b .libcHeap = some m1)
      (hal : m1.alloc n 16 .rw .libcHeap base (fun i => if i < blk.size then blk.bytes i else .undef) hsz (by decide) hbpos hba hdisj = (bid, m2)) :
      AllocOk "realloc" [.ptr b 0 sub, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m2 os

inductive MemStrOk :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | memcpy_zero_c2y (dst src : Val) (m : Mem) (os : OSState)
      (hdst : isLiveOrNull m dst) (hsrc : isLiveOrNull m src) :
      MemStrOk "memcpy" [dst, src, .int .u64 0] m os dst m os
  | memcpy_ok (bd bs : BlockId) (od os_ : Int64) (sd ss : SubObj) (n : Nat) (bytes : List MemByte) (m m' : Mem) (os : OSState)
      (hdis : disjointRanges bd od bs os_ n = true)
      (hrd : m.readBytes bs os_ ss n = some bytes)
      (hwr : m.writeBytes bd od sd bytes = some m') :
      MemStrOk "memcpy" [.ptr bd od sd, .ptr bs os_ ss, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bd od sd) m' os
  | memmove_zero_c2y (dst src : Val) (m : Mem) (os : OSState)
      (hdst : isLiveOrNull m dst) (hsrc : isLiveOrNull m src) :
      MemStrOk "memmove" [dst, src, .int .u64 0] m os dst m os
  | memmove_ok (bd bs : BlockId) (od os_ : Int64) (sd ss : SubObj) (n : Nat) (bytes : List MemByte) (m m' : Mem) (os : OSState)
      (hrd : m.readBytes bs os_ ss n = some bytes)
      (hwr : m.writeBytes bd od sd bytes = some m') :
      MemStrOk "memmove" [.ptr bd od sd, .ptr bs os_ ss, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bd od sd) m' os
  | memset_zero_c2y (dst : Val) (c : BitVec 32) (m : Mem) (os : OSState)
      (hdst : isLiveOrNull m dst) :
      MemStrOk "memset" [dst, .int .i32 c, .int .u64 0] m os dst m os
  | memset_ok (bd : BlockId) (od : Int64) (sd : SubObj) (c : BitVec 32) (n : Nat) (m m' : Mem) (os : OSState)
      (hwr : m.writeBytes bd od sd (List.replicate n (.byte (UInt8.ofNat (c.toNat % 256)))) = some m') :
      MemStrOk "memset" [.ptr bd od sd, .int .i32 c, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bd od sd) m' os
  | strlen_ok (b : BlockId) (off : Int64) (sub : SubObj) (len : Nat) (m : Mem) (os : OSState)
      (hlen : m.strlenAt b off sub = some len) :
      MemStrOk "strlen" [.ptr b off sub] m os (.int .u64 (BitVec.ofNat 64 len)) m os
  | strcmp_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (l1 l2 : Nat) (r1 r2 : List MemByte) (bs1 bs2 : List UInt8) (ret : BitVec 32) (m : Mem) (os : OSState)
      (h1 : m.strlenAt b1 o1 s1 = some l1 ∧ m.readBytes b1 o1 s1 (l1 + 1) = some r1 ∧ allConcreteBytes r1 = some bs1)
      (h2 : m.strlenAt b2 o2 s2 = some l2 ∧ m.readBytes b2 o2 s2 (l2 + 1) = some r2 ∧ allConcreteBytes r2 = some bs2)
      (hret : sameSign (cmpBytes bs1 bs2) ret) :
      MemStrOk "strcmp" [.ptr b1 o1 s1, .ptr b2 o2 s2] m os (.int .i32 ret) m os

inductive PosixFdOk :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | open_ok (b : BlockId) (off : Int64) (sub : SubObj) (plen : Nat) (flags : BitVec 32) (rest : List Val) (fd : Int32) (m : Mem) (os : OSState)
      (hpath : m.strlenAt b off sub = some plen)
      (hfd : fd = -1 ∨ (0 ≤ fd.toInt ∧ fd ∉ os.openFds)) :
      PosixFdOk "open" (.ptr b off sub :: .int .i32 flags :: rest) m os
        (.int .i32 (BitVec.ofInt 32 fd.toInt)) m (if fd == -1 then os else { os with openFds := fd :: os.openFds })
  | open_creat_fail (b : BlockId) (off : Int64) (sub : SubObj) (plen : Nat) (flags : BitVec 32) (rest : List Val) (err : Int) (m : Mem) (os : OSState)
      (hpath : m.strlenAt b off sub = some plen)
      (hneed : openNeedsMode flags = true) :
      PosixFdOk "open" (.ptr b off sub :: .int .i32 flags :: rest) m os
        (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os err) os
  | fcntl_getfd_ok (fd : BitVec 32) (res : Int32) (m : Mem) (os : OSState)
      (hres : res = -1 ∨ 0 ≤ res.toInt) :
      PosixFdOk "fcntl" [.int .i32 fd, .int .i32 posixFGetfd] m os
        (.int .i32 (BitVec.ofInt 32 res.toInt)) m os
  | fcntl_other (args : List Val) (m m' : Mem) (os os' : OSState) (ret : Val)
      (hnot : ∀ fd, args ≠ [.int .i32 fd, .int .i32 posixFGetfd])
      (hok : fcntlExtOk args m os = true)
      (hstep : ∃ o, fcntlExtRun o args m os = (ret, m', os')) :
      PosixFdOk "fcntl" args m os ret m' os'
  | signal_ign_ok (signum : BitVec 32) (sig : CTy) (ret : Val) (m : Mem) (os : OSState)
      (hsig : sig.unqual = .fnPtr .void [.int .i32] false)
      (hret : ret = .null ∨ ∃ sym, ret = .fnPtr sym sig) :
      PosixFdOk "signal" [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] m os ret m
        (setSigHandler os signum.toInt (.fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig))
  | signal_other (args : List Val) (m m' : Mem) (os os' : OSState) (ret : Val)
      (hnot : ∀ signum sig, args ≠ [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig])
      (hok : signalExtOk args = true)
      (hstep : signalExtRun args m os = (ret, m', os')) :
      PosixFdOk "signal" args m os ret m' os'

/-- Composed non-UB transition relation across the externals that have a logic summary. -/
inductive ExtOk :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | alloc : AllocOk fn args m os ret m' os' → ExtOk fn args m os ret m' os'
  | memStr : MemStrOk fn args m os ret m' os' → ExtOk fn args m os ret m' os'
  | posixFd : PosixFdOk fn args m os ret m' os' → ExtOk fn args m os ret m' os'

/-- Some rule applies, and parameter-level preconditions that no rule states hold
(`open` with `O_CREAT`/`O_TMPFILE` needs its mode argument). -/
def ExtPre (fn : String) (args : List Val) (m : Mem) (os : OSState) : Prop :=
  (∃ ret m' os', ExtOk fn args m os ret m' os') ∧
  match fn, args with
  | "open", _ :: .int .i32 flags :: rest =>
    openNeedsMode flags = true →
      ∃ m0 rest', rest = .int .i32 m0 :: rest' ∨ rest = .int .u32 m0 :: rest'
  | _, _ => True

/-- The relational external-call handler: a defined outcome when `ExtPre` holds, else UB. No
external that has a logic summary ends the program, so `.exit` is never an outcome. -/
def ExtStep : ExtHandler := fun fn args m os out =>
  match out with
  | .ok ret m' os' => ExtPre fn args m os ∧ ExtOk fn args m os ret m' os'
  | .ub => ¬ ExtPre fn args m os
  | .exit .. | .callFn .. => False


/-! ## `Libc.call` produces only outcomes of the relational view

Proved for the externals that have logic summaries in `LibcSound`. -/

private theorem extOk_inv_alloc {fn : String} {args : List Val}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (hfn : fn = "malloc" ∨ fn = "calloc" ∨ fn = "free" ∨ fn = "realloc")
    (h : ExtOk fn args m os ret m' os') : AllocOk fn args m os ret m' os' := by
  cases h with
  | alloc h => exact h
  | memStr h => cases h <;> simp at hfn
  | posixFd h => cases h <;> simp at hfn

private theorem extOk_inv_memStr {fn : String} {args : List Val}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (hfn : fn = "memcpy" ∨ fn = "memmove" ∨ fn = "memset" ∨ fn = "strlen" ∨ fn = "strcmp")
    (h : ExtOk fn args m os ret m' os') : MemStrOk fn args m os ret m' os' := by
  cases h with
  | memStr h => exact h
  | alloc h => cases h <;> simp at hfn
  | posixFd h => cases h <;> simp at hfn

private theorem extOk_inv_posixFd {fn : String} {args : List Val}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (hfn : fn = "fcntl" ∨ fn = "open" ∨ fn = "signal")
    (h : ExtOk fn args m os ret m' os') : PosixFdOk fn args m os ret m' os' := by
  cases h with
  | posixFd h => exact h
  | alloc h => cases h <;> simp at hfn
  | memStr h => cases h <;> simp at hfn

/-- A defined outcome of an external whose only precondition is that some rule applies. -/
private theorem extStep_ok {fn : String} {args : List Val}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (hname : fn ≠ "open")
    (h : ExtOk fn args m os ret m' os') : ExtStep fn args m os (.ok ret m' os') := by
  refine ⟨⟨⟨ret, m', os', h⟩, ?_⟩, h⟩
  split <;> simp_all

private theorem cast_u64 {P : BitVec 64 → Prop} (n : BitVec 64) (h : P (BitVec.ofNat 64 n.toNat)) : P n := by
  have e : BitVec.ofNat 64 n.toNat = n := by simp
  exact e ▸ h

private theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toNat = n := by
  simp only [BitVec.toNat_ofNat]; omega

/-- `toNat_ofNat_lt` at the width as `Val.int .u64` spells it. -/
private theorem toNat_ofNat_lt' {n : Nat} (h : n < 2 ^ 63) :
    @BitVec.toNat IntKind.u64.bits (BitVec.ofNat 64 n) = n := toNat_ofNat_lt h

private theorem allocArr_replicate_eq_alloc (m : Mem) (sz al : Nat) (p : Perm) (d : AllocDomain)
    (ba : Nat) (fill : MemByte) (hsz : sz < ptrDiffLimit) (hal : 0 < al)
    (hpos : 0 < ba) (hba : ba % al = 0) (hdisj : m.disjointAddr ba sz = true) :
    m.allocArr sz al p d ba (Array.replicate sz fill) Array.size_replicate hsz hal hpos hba hdisj =
    m.alloc sz al p d ba (fun _ => fill) hsz hal hpos hba hdisj := by
  have harr : Array.replicate sz fill = Array.ofFn (n := sz) (fun _ => fill) := by
    apply Array.ext <;> simp
  simp [Mem.alloc, Mem.allocArr, harr]

private theorem allocHeap_cases (o : Oracle) (n : Nat) (fill : MemByte) (m : Mem) (os : OSState) :
    allocHeap o n fill m os = .ok .null m os ∨
    ∃ (hsz : n < ptrDiffLimit) (base : Nat) (hpos : 0 < base) (hba : base % 16 = 0)
      (hdisj : m.disjointAddr base n = true) (bid : BlockId) (m' : Mem),
      m.alloc n 16 .rw .libcHeap base (fun _ => fill) hsz (by decide) hpos hba hdisj = (bid, m') ∧
      allocHeap o n fill m os = .ok (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m' os := by
  unfold allocHeap
  split
  next hsz =>
    have heq := allocArr_replicate_eq_alloc m n 16 .rw .libcHeap (heapBase m o n).1 fill hsz.2 (by decide)
      (heapBase m o n).2.1 (heapBase m o n).2.2.1 (heapBase m o n).2.2.2
    exact Or.inr ⟨hsz.2, (heapBase m o n).1, (heapBase m o n).2.1, (heapBase m o n).2.2.1, (heapBase m o n).2.2.2,
      _, _, heq.symm, rfl⟩
  next => exact Or.inl rfl

private theorem extStep_ub {fn : String} {args : List Val} {m : Mem} {os : OSState}
    (h : ∀ ret m' os', ¬ ExtOk fn args m os ret m' os') : ExtStep fn args m os .ub :=
  fun ⟨⟨ret, m', os', hok⟩, _⟩ => h ret m' os' hok

private theorem malloc_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "malloc" args m os ret m' os') : ∃ n, args = [.int .u64 n] := by
  have ha := extOk_inv_alloc (by simp) h
  generalize hfn : ("malloc" : String) = fn at ha
  cases ha <;> first | (simp at hfn; done) | exact ⟨_, rfl⟩

private theorem calloc_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "calloc" args m os ret m' os') : ∃ k n, args = [.int .u64 k, .int .u64 n] := by
  have ha := extOk_inv_alloc (by simp) h
  generalize hfn : ("calloc" : String) = fn at ha
  cases ha <;> first | (simp at hfn; done) | exact ⟨_, _, rfl⟩

private theorem free_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "free" args m os ret m' os') :
    args = [.null] ∨ ∃ b sub m1, args = [.ptr b 0 sub] ∧ m.freeInDomain b .libcHeap = some m1 := by
  have ha := extOk_inv_alloc (by simp) h
  generalize hfn : ("free" : String) = fn at ha
  cases ha <;> first | (simp at hfn; done) | exact Or.inl rfl | exact Or.inr ⟨_, _, _, rfl, ‹_›⟩

private theorem realloc_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "realloc" args m os ret m' os') :
    (∃ n, args = [.null, .int .u64 n]) ∨
    ∃ b sub n blk, args = [.ptr b 0 sub, .int .u64 n] ∧ n ≠ 0 ∧ m.blocks b = some blk ∧ blk.domain = .libcHeap := by
  have ha := extOk_inv_alloc (by simp) h
  generalize hfn : ("realloc" : String) = fn at ha
  cases ha <;> first
    | (simp at hfn; done)
    | exact Or.inl ⟨_, rfl⟩
    | (refine Or.inr ⟨_, _, _, _, rfl, ?_, (‹_ ∧ _› : _ ∧ _).1, (‹_ ∧ _› : _ ∧ _).2⟩
       first
         | assumption
         | (intro h0
            have h1 : (BitVec.ofNat 64 _).toNat = 0 := congrArg BitVec.toNat h0
            simp only [BitVec.toNat_ofNat] at h1
            have hl : ptrDiffLimit = 2 ^ 63 := rfl
            omega))

theorem malloc_refines (o : Oracle) (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "malloc" args m os (malloc o args m os) := by
  unfold malloc
  split
  next n =>
    rcases allocHeap_cases o n.toNat .undef m os with h | ⟨hsz, base, hpos, hba, hdisj, bid, m', hal, h⟩
    · rw [h]
      exact extStep_ok (by decide) (.alloc (cast_u64 (P := fun x => AllocOk "malloc" [.int .u64 x] m os .null m os) n
        (.malloc_null n.toNat m os)))
    · rw [h]
      exact extStep_ok (by decide) (.alloc (cast_u64
        (P := fun x => AllocOk "malloc" [.int .u64 x] m os (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩) m' os) n
        (.malloc_ok n.toNat hsz base hpos hba m m' hdisj bid os hal)))
  next hne =>
    exact extStep_ub fun _ _ _ hok => by
      obtain ⟨n, h⟩ := malloc_inv hok
      exact hne n h

theorem calloc_refines (o : Oracle) (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "calloc" args m os (calloc o args m os) := by
  unfold calloc
  split
  next k n =>
    rcases allocHeap_cases o (k.toNat * n.toNat) (.byte 0) m os with h | ⟨hsz, base, hpos, hba, hdisj, bid, m', hal, h⟩
    · rw [h]
      exact extStep_ok (by decide) (.alloc (cast_u64 (P := fun x => AllocOk "calloc" [.int .u64 x, .int .u64 n] m os .null m os) k
        (cast_u64 (P := fun y => AllocOk "calloc" [.int .u64 (BitVec.ofNat 64 k.toNat), .int .u64 y] m os .null m os) n
          (.calloc_null k.toNat n.toNat m os))))
    · rw [h]
      exact extStep_ok (by decide) (.alloc (cast_u64
        (P := fun x => AllocOk "calloc" [.int .u64 x, .int .u64 n] m os (.ptr bid 0 ⟨0, k.toNat * n.toNat, Nat.zero_le _⟩) m' os) k
        (cast_u64 (P := fun y => AllocOk "calloc" [.int .u64 (BitVec.ofNat 64 k.toNat), .int .u64 y] m os
            (.ptr bid 0 ⟨0, k.toNat * n.toNat, Nat.zero_le _⟩) m' os) n
          (.calloc_ok k.toNat n.toNat hsz base hpos hba m m' hdisj bid os hal))))
  next hne =>
    exact extStep_ub fun _ _ _ hok => by
      obtain ⟨k, n, h⟩ := calloc_inv hok
      exact hne k n h

theorem free_refines (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "free" args m os (free args m os) := by
  unfold free
  split
  next => exact extStep_ok (by decide) (.alloc (.free_null m os))
  next b off sub =>
    split
    next hoff =>
      subst hoff
      split
      next m' hfr => exact extStep_ok (by decide) (.alloc (.free_ok b sub m m' os hfr))
      next hfr =>
        exact extStep_ub fun _ _ _ hok => by
          rcases free_inv hok with h | ⟨b', sub', m1, h, hf⟩
          · cases h
          · cases h; rw [hfr] at hf; cases hf
    next hoff =>
      exact extStep_ub fun _ _ _ hok => by
        rcases free_inv hok with h | ⟨b', sub', m1, h, hf⟩
        · cases h
        · cases h; exact hoff rfl
  next h1 h2 =>
    exact extStep_ub fun _ _ _ hok => by
      rcases free_inv hok with h | ⟨b', sub', m1, h, hf⟩
      · exact h1 h
      · exact h2 _ _ _ h

theorem realloc_refines (o : Oracle) (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "realloc" args m os (realloc o args m os) := by
  unfold realloc
  split
  next n =>
    rcases allocHeap_cases o n.toNat .undef m os with h | ⟨hsz, base, hpos, hba, hdisj, bid, m', hal, h⟩
    · rw [h]
      exact extStep_ok (by decide) (.alloc (cast_u64
        (P := fun x => AllocOk "realloc" [.null, .int .u64 x] m os .null m os) n
        (.realloc_null_ok n.toNat .null m m os os (.malloc_null n.toNat m os))))
    · rw [h]
      exact extStep_ok (by decide) (.alloc (cast_u64
        (P := fun x => AllocOk "realloc" [.null, .int .u64 x] m os (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩) m' os) n
        (.realloc_null_ok n.toNat _ m m' os os (.malloc_ok n.toNat hsz base hpos hba m m' hdisj bid os hal))))
  next b off sub n =>
    split
    next blk hblk =>
      split
      next hc =>
        obtain ⟨hoff, hn, hdom⟩ := hc
        subst hoff
        split
        next hsz =>
          split
          next m1 hfr =>
            have hpos : 0 < n.toNat := by
              rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
              · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hn
              · exact h0
            exact extStep_ok (by decide) (.alloc (cast_u64
              (P := fun x => AllocOk "realloc" [.ptr b 0 sub, .int .u64 x] m os _ _ os) n
              (.realloc_ok b _ sub n.toNat hpos hsz.2 (heapBase m1 o n.toNat).1 (heapBase m1 o n.toNat).2.1
                (heapBase m1 o n.toNat).2.2.1 blk m m1 _ (heapBase m1 o n.toNat).2.2.2 os ⟨hblk, hdom⟩ hfr rfl)))
          next hfr =>
            have hf : (AllocDomain.libcHeap == AllocDomain.libcHeap) = false := by
              simpa [Mem.freeInDomain, hblk, hdom] using hfr
            exact absurd hf (by decide)
        next hsz => exact extStep_ok (by decide) (.alloc (.realloc_oom b sub n hn blk m os ⟨hblk, hdom⟩))
      next hc =>
        exact extStep_ub fun _ _ _ hok => by
          rcases realloc_inv hok with ⟨n', h⟩ | ⟨b', sub', n', blk', h, hn', hb', hd'⟩
          · cases h
          · cases h
            rw [hblk] at hb'; cases hb'
            exact hc ⟨rfl, hn', hd'⟩
    next hblk =>
      exact extStep_ub fun _ _ _ hok => by
        rcases realloc_inv hok with ⟨n', h⟩ | ⟨b', sub', n', blk', h, hn', hb', hd'⟩
        · cases h
        · cases h
          rw [hblk] at hb'; cases hb'
  next h1 h2 =>
    exact extStep_ub fun _ _ _ hok => by
      rcases realloc_inv hok with ⟨n', h⟩ | ⟨b', sub', n', blk', h, hn', hb', hd'⟩
      · exact h1 _ h
      · exact h2 _ _ _ _ h

/-! ### POSIX descriptors and signals -/

private theorem fcntl_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "fcntl" args m os ret m' os') :
    (∃ fd, args = [.int .i32 fd, .int .i32 posixFGetfd]) ∨
    ((∀ fd, args ≠ [.int .i32 fd, .int .i32 posixFGetfd]) ∧ fcntlExtOk args m os = true) := by
  have ha := extOk_inv_posixFd (by simp) h
  generalize hfn : ("fcntl" : String) = fn at ha
  cases ha <;> first | (simp at hfn; done) | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨‹_›, ‹_›⟩

private theorem signal_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "signal" args m os ret m' os') :
    (∃ signum sig, args = [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] ∧
      sig.unqual = .fnPtr .void [.int .i32] false) ∨
    ((∀ signum sig, args ≠ [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig]) ∧
      signalExtOk args = true) := by
  have ha := extOk_inv_posixFd (by simp) h
  generalize hfn : ("signal" : String) = fn at ha
  cases ha <;> first | (simp at hfn; done) | exact Or.inl ⟨_, _, rfl, ‹_›⟩ | exact Or.inr ⟨‹_›, ‹_›⟩

private theorem open_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "open" args m os ret m' os') :
    ∃ b off sub plen flags rest, args = .ptr b off sub :: .int .i32 flags :: rest ∧
      m.strlenAt b off sub = some plen := by
  have ha := extOk_inv_posixFd (by simp) h
  generalize hfn : ("open" : String) = fn at ha
  cases ha <;> first | (simp at hfn; done) | exact ⟨_, _, _, _, _, _, rfl, ‹_›⟩

private theorem hasModeArg_iff {rest : List Val} :
    hasModeArg rest = true ↔ ∃ m0 rest', rest = .int .i32 m0 :: rest' ∨ rest = .int .u32 m0 :: rest' := by
  constructor
  · intro h
    unfold hasModeArg at h
    split at h
    next m0 rest' => exact ⟨m0, rest', Or.inl rfl⟩
    next m0 rest' => exact ⟨m0, rest', Or.inr rfl⟩
    next => cases h
  · rintro ⟨m0, rest', rfl | rfl⟩ <;> rfl

theorem fcntlFull_refines (o : Oracle) (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "fcntl" args m os (fcntlFull o args m os) := by
  have handleOther (hnot : ∀ fd, args ≠ [.int .i32 fd, .int .i32 posixFGetfd]) :
      ExtStep "fcntl" args m os (fcntlExt o args m os) := by
    unfold fcntlExt
    cases hok : fcntlExtOk args m os with
    | true =>
      simp only [↓reduceIte]
      exact extStep_ok (by decide) (.posixFd (.fcntl_other args m _ os _ _ hnot hok ⟨o, rfl⟩))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine extStep_ub fun _ _ _ h => ?_
      rcases fcntl_inv h with ⟨fd, hargs⟩ | ⟨_, hok'⟩
      · exact hnot fd hargs
      · rw [hok] at hok'; cases hok'
  unfold fcntlFull
  split
  next fd cmd =>
    split
    next hcmd =>
      have hc : cmd = posixFGetfd := BitVec.eq_of_toNat_eq hcmd
      subst hc
      unfold fcntl
      refine extStep_ok (by decide) (.posixFd (.fcntl_getfd_ok fd _ m os ?_))
      split
      next h => exact Or.inr h.2
      next => exact Or.inl rfl
    next hcmd =>
      exact handleOther fun fd' heq => by cases heq; exact hcmd rfl
  next hne =>
    exact handleOther fun fd' heq => hne fd' posixFGetfd heq

theorem signalFull_refines (o : Oracle) (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "signal" args m os (signalFull o args m os) := by
  have handleOther (hnot : ∀ signum sig, args ≠ [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig]) :
      ExtStep "signal" args m os (signalExt args m os) := by
    unfold signalExt
    cases hok : signalExtOk args with
    | true =>
      simp only [↓reduceIte]
      exact extStep_ok (by decide) (.posixFd (.signal_other args m _ os _ _ hnot hok rfl))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine extStep_ub fun _ _ _ h => ?_
      rcases signal_inv h with ⟨s, sig, hargs, _⟩ | ⟨_, hok'⟩
      · exact hnot s sig hargs
      · rw [hok] at hok'; cases hok'
  unfold signalFull
  split
  next signum sym sig =>
    split
    next hsym =>
      subst hsym
      unfold signal
      dsimp only
      by_cases hsig : sig.unqual = .fnPtr .void [.int .i32] false
      · simp only [hsig, and_self, ↓reduceIte]
        refine extStep_ok (by decide) (.posixFd (.signal_ign_ok signum sig _ m os hsig ?_))
        split
        next => exact Or.inl rfl
        next => exact Or.inr ⟨_, rfl⟩
      · simp only [hsig, and_false, ↓reduceIte]
        refine extStep_ub fun _ _ _ hok => ?_
        rcases signal_inv hok with ⟨s', sig', hargs, hsig'⟩ | ⟨hnot, _⟩
        · cases hargs; exact hsig hsig'
        · exact hnot signum sig rfl
    next hsym =>
      exact handleOther fun s' sig' heq => by cases heq; exact hsym rfl
  next hne =>
    exact handleOther fun s' sig' heq => hne s' ⟨some "__posix__", "SIG_IGN"⟩ sig' heq

theorem open_refines (o : Oracle) (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "open" args m os («open» o args m os) := by
  unfold «open»
  split
  next b off sub flags rest =>
    split
    next hc =>
      obtain ⟨hpath, hmode⟩ := hc
      obtain ⟨plen, hplen⟩ := Option.isSome_iff_exists.mp hpath
      have hfd : openResult o os = -1 ∨ (0 ≤ (openResult o os).toInt ∧ openResult o os ∉ os.openFds) := by
        unfold openResult
        split
        next h => exact Or.inr ⟨h.2.1, h.2.2⟩
        next => exact Or.inl rfl
      by_cases hm1 : openResult o os == -1
      · simp only [hm1, ↓reduceIte]
        by_cases hneed : openNeedsMode flags = true
        · simp only [hneed, ↓reduceIte]
          have hok : ExtOk "open" (.ptr b off sub :: .int .i32 flags :: rest) m os _ _ _ :=
            .posixFd (.open_creat_fail b off sub plen flags rest (oracleErrno o errnoEACCES) m os hplen hneed)
          refine ⟨⟨⟨_, _, _, hok⟩, ?_⟩, hok⟩
          show openNeedsMode flags = true → _
          exact fun hn => hasModeArg_iff.mp (hmode hn)
        · simp only [hneed]
          have hok : ExtOk "open" (.ptr b off sub :: .int .i32 flags :: rest) m os
              (.int .i32 (BitVec.ofInt 32 (-1))) m os := by
            have h := PosixFdOk.open_ok b off sub plen flags rest (-1) m os hplen (Or.inl rfl)
            exact .posixFd h
          refine ⟨⟨⟨_, _, _, hok⟩, ?_⟩, hok⟩
          show openNeedsMode flags = true → _
          exact fun hn => hasModeArg_iff.mp (hmode hn)
      · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
        have hok : ExtOk "open" (.ptr b off sub :: .int .i32 flags :: rest) m os
            (.int .i32 (BitVec.ofInt 32 (openResult o os).toInt)) m
            { os with openFds := openResult o os :: os.openFds } := by
          have h := PosixFdOk.open_ok b off sub plen flags rest (openResult o os) m os hplen hfd
          simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
          exact .posixFd h
        refine ⟨⟨⟨_, _, _, hok⟩, ?_⟩, hok⟩
        show openNeedsMode flags = true → _
        exact fun hn => hasModeArg_iff.mp (hmode hn)
    next hc =>
      rintro ⟨⟨ret, m', os', hok⟩, hpre⟩
      obtain ⟨b', off', sub', plen, flags', rest', h, hplen⟩ := open_inv hok
      cases h
      have hpre' : openNeedsMode flags = true →
          ∃ m0 rest', rest = .int .i32 m0 :: rest' ∨ rest = .int .u32 m0 :: rest' := hpre
      exact hc ⟨by rw [hplen]; rfl, fun hneed => hasModeArg_iff.mpr (hpre' hneed)⟩
  next hne =>
    exact extStep_ub fun _ _ _ hok => by
      obtain ⟨b', off', sub', plen, flags', rest', h, hplen⟩ := open_inv hok
      exact hne _ _ _ _ _ h

/-! ### Memory and strings -/

/-- A successful `readBytes` reads fewer than `2^63` bytes. -/
theorem readBytes_len_lt {m : Mem} {b : BlockId} {o : Int64} {sub : SubObj} {n : Nat} {bs : List MemByte}
    (h : m.readBytes b o sub n = some bs) : n < 2 ^ 63 := by
  unfold Mem.readBytes at h
  cases hblk : m.blocks b with
  | none => simp [hblk, bind, Option.bind] at h
  | some blk =>
    simp only [hblk, bind, Option.bind, guard, pure, Pure.pure] at h
    by_cases hin : Mem.inSubBounds blk sub o n = true
    · simp only [Mem.inSubBounds, Bool.and_eq_true, decide_eq_true_eq] at hin
      have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
    · simp [hin] at h

/-- A successful `writeBytes` writes fewer than `2^63` bytes. -/
theorem writeBytes_len_lt {m m' : Mem} {b : BlockId} {o : Int64} {sub : SubObj} {bs : List MemByte}
    (h : m.writeBytes b o sub bs = some m') : bs.length < 2 ^ 63 := by
  cases m with
  | mk blockArr hiAddr hiAddrInv stackDepth maxStackDepth strPoolMap =>
    unfold Mem.writeBytes at h
    dsimp only at h
    split at h
    · cases h
    · rename_i blk _
      split at h
      · rename_i hin
        simp only [Bool.and_eq_true, Mem.inSubBounds, decide_eq_true_eq] at hin
        have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
      · cases h

private theorem liveOrNull_iff {m : Mem} {v : Val} : liveOrNull m v = true ↔ isLiveOrNull m v := by
  cases v with
  | null => simp [liveOrNull, isLiveOrNull]
  | ptr b o s =>
    cases hb : m.blocks b with
    | none => simp [liveOrNull, isLiveOrNull, hb]
    | some blk =>
      constructor
      · intro h
        have h' : decide (0 ≤ o.toInt ∧ s.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ s.hi ∧ s.hi ≤ blk.size) = true := by
          simpa [liveOrNull, hb] using h
        exact Or.inr ⟨b, o, s, blk, rfl, hb, of_decide_eq_true h'⟩
      · rintro (h | ⟨b', o', s', blk', he, hb', h⟩)
        · cases h
        · cases he
          rw [hb] at hb'; cases hb'
          simpa [liveOrNull, hb] using h
  | _ => simp [liveOrNull, isLiveOrNull]

private theorem cstrBytes_true_iff {m : Mem} {b : BlockId} {off : Int64} {sub : SubObj} {bs : List UInt8} :
    cstrBytes m b off sub true = some bs ↔
      ∃ l r, m.strlenAt b off sub = some l ∧ m.readBytes b off sub (l + 1) = some r ∧ allConcreteBytes r = some bs := by
  simp [cstrBytes, Option.bind_eq_some_iff]

private theorem sameSign_cmpResult (o : Oracle) (c : Int32) : sameSign c (cmpResult o c) := by
  unfold cmpResult
  split
  next h => exact h
  next =>
    have ht : (BitVec.ofInt 32 c.toInt).toInt = c.toInt := by
      have hlo := Int32.le_toInt c
      have hhi := Int32.toInt_lt c
      rw [BitVec.toInt_ofInt]
      change Int.bmod c.toInt (2 ^ 32 : Nat) = c.toInt
      exact Int.bmod_eq_of_le (by omega) (by omega)
    exact ⟨by rw [ht], by rw [ht]⟩

private theorem strlen_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "strlen" args m os ret m' os') :
    ∃ b off sub len, args = [.ptr b off sub] ∧ m.strlenAt b off sub = some len := by
  have ha := extOk_inv_memStr (by simp) h
  generalize hfn : ("strlen" : String) = fn at ha
  cases ha <;> first | (simp at hfn; done) | exact ⟨_, _, _, _, rfl, ‹_›⟩

private theorem strcmp_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "strcmp" args m os ret m' os') :
    ∃ b1 o1 s1 b2 o2 s2 bs1 bs2, args = [.ptr b1 o1 s1, .ptr b2 o2 s2] ∧
      cstrBytes m b1 o1 s1 true = some bs1 ∧ cstrBytes m b2 o2 s2 true = some bs2 := by
  have ha := extOk_inv_memStr (by simp) h
  generalize hfn : ("strcmp" : String) = fn at ha
  cases ha <;> first
    | (simp at hfn; done)
    | (rename_i _ h1 h2
       exact ⟨_, _, _, _, _, _, _, _, rfl, cstrBytes_true_iff.mpr ⟨_, _, h1⟩, cstrBytes_true_iff.mpr ⟨_, _, h2⟩⟩)

private theorem memset_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "memset" args m os ret m' os') :
    (∃ dst c, args = [dst, .int .i32 c, .int .u64 0] ∧ liveOrNull m dst = true) ∨
    ∃ bd od sd c n m1, args = [.ptr bd od sd, .int .i32 c, .int .u64 n] ∧
      m.writeBytes bd od sd (List.replicate n.toNat (.byte (UInt8.ofNat (c.toNat % 256)))) = some m1 := by
  have ha := extOk_inv_memStr (by simp) h
  generalize hfn : ("memset" : String) = fn at ha
  cases ha <;> first
    | (simp at hfn; done)
    | (refine Or.inl ⟨_, _, rfl, liveOrNull_iff.mpr ?_⟩; assumption)
    | (rename_i hwr
       refine Or.inr ⟨_, _, _, _, _, m', rfl, ?_⟩
       rw [toNat_ofNat_lt' (by simpa using writeBytes_len_lt hwr)]
       exact hwr)

private theorem memmove_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "memmove" args m os ret m' os') :
    (∃ dst src, args = [dst, src, .int .u64 0] ∧
      liveOrNull m dst = true ∧ liveOrNull m src = true) ∨
    ∃ bd od sd bs os_ ss n m1, args = [.ptr bd od sd, .ptr bs os_ ss, .int .u64 n] ∧
      (m.readBytes bs os_ ss n.toNat).bind (m.writeBytes bd od sd) = some m1 := by
  have ha := extOk_inv_memStr (by simp) h
  generalize hfn : ("memmove" : String) = fn at ha
  cases ha <;> first
    | (simp at hfn; done)
    | (refine Or.inl ⟨_, _, rfl, liveOrNull_iff.mpr ?_, liveOrNull_iff.mpr ?_⟩ <;> assumption)
    | (rename_i hrd hwr
       refine Or.inr ⟨_, _, _, _, _, _, _, m', rfl, ?_⟩
       rw [toNat_ofNat_lt' (readBytes_len_lt hrd), hrd]
       exact hwr)

private theorem memcpy_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : ExtOk "memcpy" args m os ret m' os') :
    (∃ dst src, args = [dst, src, .int .u64 0] ∧
      liveOrNull m dst = true ∧ liveOrNull m src = true) ∨
    ∃ bd od sd bs os_ ss n m1, args = [.ptr bd od sd, .ptr bs os_ ss, .int .u64 n] ∧
      disjointRanges bd od bs os_ n.toNat = true ∧
      (m.readBytes bs os_ ss n.toNat).bind (m.writeBytes bd od sd) = some m1 := by
  have ha := extOk_inv_memStr (by simp) h
  generalize hfn : ("memcpy" : String) = fn at ha
  cases ha <;> first
    | (simp at hfn; done)
    | (refine Or.inl ⟨_, _, rfl, liveOrNull_iff.mpr ?_, liveOrNull_iff.mpr ?_⟩ <;> assumption)
    | (rename_i hdis hrd hwr
       refine Or.inr ⟨_, _, _, _, _, _, _, m', rfl, ?_, ?_⟩
       · rw [toNat_ofNat_lt' (readBytes_len_lt hrd)]; exact hdis
       · rw [toNat_ofNat_lt' (readBytes_len_lt hrd), hrd]; exact hwr)

theorem strlen_refines (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "strlen" args m os (strlen args m os) := by
  unfold strlen
  split
  next b off sub =>
    split
    next len h => exact extStep_ok (by decide) (.memStr (.strlen_ok b off sub len m os h))
    next h =>
      exact extStep_ub fun _ _ _ hok => by
        obtain ⟨b', off', sub', len, ha, hl⟩ := strlen_inv hok
        cases ha
        rw [h] at hl; cases hl
  next hne =>
    exact extStep_ub fun _ _ _ hok => by
      obtain ⟨b', off', sub', len, ha, hl⟩ := strlen_inv hok
      exact hne _ _ _ ha

theorem strcmp_refines (o : Oracle) (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "strcmp" args m os (strcmp o args m os) := by
  unfold strcmp
  split
  next b1 o1 s1 b2 o2 s2 =>
    split
    next bs1 bs2 h1 h2 =>
      obtain ⟨l1, r1, h1⟩ := cstrBytes_true_iff.mp h1
      obtain ⟨l2, r2, h2⟩ := cstrBytes_true_iff.mp h2
      exact extStep_ok (by decide) (.memStr (.strcmp_ok b1 b2 o1 o2 s1 s2 l1 l2 r1 r2 bs1 bs2 _ m os h1 h2
        (sameSign_cmpResult o _)))
    next hne =>
      exact extStep_ub fun _ _ _ hok => by
        obtain ⟨_, _, _, _, _, _, bs1, bs2, ha, h1, h2⟩ := strcmp_inv hok
        cases ha
        exact hne bs1 bs2 h1 h2
  next hne =>
    exact extStep_ub fun _ _ _ hok => by
      obtain ⟨_, _, _, _, _, _, bs1, bs2, ha, h1, h2⟩ := strcmp_inv hok
      exact hne _ _ _ _ _ _ ha

theorem memset_refines (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "memset" args m os (memset args m os) := by
  unfold memset
  split
  next dst c n =>
    split
    next hz =>
      obtain ⟨hn, hd⟩ := hz
      subst hn
      exact extStep_ok (by decide) (.memStr (.memset_zero_c2y dst c m os (liveOrNull_iff.mp hd)))
    next hz =>
      split
      next bd od sd =>
        split
        next m' h =>
          exact extStep_ok (by decide) (.memStr (cast_u64
            (P := fun x => MemStrOk "memset" [.ptr bd od sd, .int .i32 c, .int .u64 x] m os (.ptr bd od sd) m' os) n
            (.memset_ok bd od sd c n.toNat m m' os h)))
        next h =>
          exact extStep_ub fun _ _ _ hok => by
            rcases memset_inv hok with ⟨_, _, ha, hd⟩ | ⟨_, _, _, _, _, m1, ha, hw⟩
            · cases ha; exact hz ⟨rfl, hd⟩
            · cases ha; rw [h] at hw; cases hw
      next hne =>
        exact extStep_ub fun _ _ _ hok => by
          rcases memset_inv hok with ⟨_, _, ha, hd⟩ | ⟨_, _, _, _, _, m1, ha, hw⟩
          · cases ha; exact hz ⟨rfl, hd⟩
          · cases ha; exact hne _ _ _ rfl
  next hne =>
    exact extStep_ub fun _ _ _ hok => by
      rcases memset_inv hok with ⟨_, _, ha, _⟩ | ⟨_, _, _, _, _, m1, ha, _⟩
      · exact hne _ _ _ ha
      · exact hne _ _ _ ha

theorem memmove_refines (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "memmove" args m os (memmove args m os) := by
  unfold memmove
  split
  next dst src n =>
    split
    next hz =>
      obtain ⟨hn, hd, hs⟩ := hz
      subst hn
      exact extStep_ok (by decide) (.memStr (.memmove_zero_c2y dst src m os (liveOrNull_iff.mp hd) (liveOrNull_iff.mp hs)))
    next hz =>
      split
      next bd od sd bs os_ ss =>
        split
        next m' h =>
          obtain ⟨bytes, hrd, hwr⟩ := Option.bind_eq_some_iff.mp h
          exact extStep_ok (by decide) (.memStr (cast_u64
            (P := fun x => MemStrOk "memmove" [.ptr bd od sd, .ptr bs os_ ss, .int .u64 x] m os (.ptr bd od sd) m' os) n
            (.memmove_ok bd bs od os_ sd ss n.toNat bytes m m' os hrd hwr)))
        next h =>
          exact extStep_ub fun _ _ _ hok => by
            rcases memmove_inv hok with ⟨_, _, ha, hd, hs⟩ | ⟨_, _, _, _, _, _, _, m1, ha, hw⟩
            · cases ha; exact hz ⟨rfl, hd, hs⟩
            · cases ha; rw [h] at hw; cases hw
      next hne =>
        exact extStep_ub fun _ _ _ hok => by
          rcases memmove_inv hok with ⟨_, _, ha, hd, hs⟩ | ⟨_, _, _, _, _, _, _, m1, ha, hw⟩
          · cases ha; exact hz ⟨rfl, hd, hs⟩
          · cases ha; exact hne _ _ _ _ _ _ rfl rfl
  next hne =>
    exact extStep_ub fun _ _ _ hok => by
      rcases memmove_inv hok with ⟨_, _, ha, _, _⟩ | ⟨_, _, _, _, _, _, _, m1, ha, _⟩
      · exact hne _ _ _ ha
      · exact hne _ _ _ ha

theorem memcpy_refines (args : List Val) (m : Mem) (os : OSState) :
    ExtStep "memcpy" args m os (memcpy args m os) := by
  unfold memcpy
  split
  next dst src n =>
    split
    next hz =>
      obtain ⟨hn, hd, hs⟩ := hz
      subst hn
      exact extStep_ok (by decide) (.memStr (.memcpy_zero_c2y dst src m os (liveOrNull_iff.mp hd) (liveOrNull_iff.mp hs)))
    next hz =>
      split
      next bd od sd bs os_ ss =>
        split
        next hdis =>
          split
          next m' h =>
            obtain ⟨bytes, hrd, hwr⟩ := Option.bind_eq_some_iff.mp h
            exact extStep_ok (by decide) (.memStr (cast_u64
              (P := fun x => MemStrOk "memcpy" [.ptr bd od sd, .ptr bs os_ ss, .int .u64 x] m os (.ptr bd od sd) m' os) n
              (.memcpy_ok bd bs od os_ sd ss n.toNat bytes m m' os hdis hrd hwr)))
          next h =>
            exact extStep_ub fun _ _ _ hok => by
              rcases memcpy_inv hok with ⟨_, _, ha, hd, hs⟩ | ⟨_, _, _, _, _, _, _, m1, ha, hdis', hw⟩
              · cases ha; exact hz ⟨rfl, hd, hs⟩
              · cases ha; rw [h] at hw; cases hw
        next hdis =>
          exact extStep_ub fun _ _ _ hok => by
            rcases memcpy_inv hok with ⟨_, _, ha, hd, hs⟩ | ⟨_, _, _, _, _, _, _, m1, ha, hdis', hw⟩
            · cases ha; exact hz ⟨rfl, hd, hs⟩
            · cases ha; exact hdis hdis'
      next hne =>
        exact extStep_ub fun _ _ _ hok => by
          rcases memcpy_inv hok with ⟨_, _, ha, hd, hs⟩ | ⟨_, _, _, _, _, _, _, m1, ha, hdis', hw⟩
          · cases ha; exact hz ⟨rfl, hd, hs⟩
          · cases ha; exact hne _ _ _ _ _ _ rfl rfl
  next hne =>
    exact extStep_ub fun _ _ _ hok => by
      rcases memcpy_inv hok with ⟨_, _, ha, hd, hs⟩ | ⟨_, _, _, _, _, _, _, m1, ha, hdis', hw⟩
      · exact hne _ _ _ ha
      · exact hne _ _ _ ha

/-! ### The composed model -/

/-- Externals whose `Libc.call` outcomes are proved to lie in the relational view. -/
def refinedNames : List String :=
  ["malloc", "calloc", "free", "realloc", "memcpy", "memmove", "memset", "strlen", "strcmp", "fcntl", "open", "signal"]

/-- Every outcome of the executable model, for a refined external, is an outcome of `ExtStep`. -/
theorem call_refines (o : Oracle) (args : List Val) (m : Mem) (os : OSState) {fn : String}
    (hfn : fn ∈ refinedNames) : ExtStep fn args m os (call o fn args m os) := by
  simp only [refinedNames, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact malloc_refines o args m os
  · exact calloc_refines o args m os
  · exact free_refines args m os
  · exact realloc_refines o args m os
  · exact memcpy_refines args m os
  · exact memmove_refines args m os
  · exact memset_refines args m os
  · exact strlen_refines args m os
  · exact strcmp_refines o args m os
  · exact fcntlFull_refines o args m os
  · exact open_refines o args m os
  · exact signalFull_refines o args m os

end Logic.Soundness.LibcRel
