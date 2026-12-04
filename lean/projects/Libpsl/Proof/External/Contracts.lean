import Libpsl.External.Contracts

/-! Supporting proofs for the explicit libc boundary contracts. -/

namespace Libpsl.External

open C99 Machine C99.Spec

private theorem progress_of_extok {ext : ExtHandler} {fn : String} {args : List Val}
    {m : Mem} {os : OSState}
    (hext : ∀ out, ext fn args m os out ↔ Libc.ExtStep fn args m os out)
    {rv : Val} {m' : Mem} {os' : OSState} (hok : Libc.ExtOk fn args m os rv m' os') :
    ∃ r m1 os1, ext fn args m os (.ok r m1 os1) := by
  exact ⟨rv, m', os', (hext (.ok rv m' os')).mpr hok⟩

private theorem noUB_of_progress {ext : ExtHandler} {fn : String} {args : List Val}
    {m : Mem} {os : OSState}
    (hext : ∀ out, ext fn args m os out ↔ Libc.ExtStep fn args m os out)
    (hex : ∃ rv m' os', ext fn args m os (.ok rv m' os')) : ¬ ext fn args m os .ub := by
  intro hub
  have hub' := (hext .ub).mp hub
  exact hub' (by
    rcases hex with ⟨rv, m', os', hok⟩
    exact ⟨rv, m', os', (hext (.ok rv m' os')).mp hok⟩)

/-- A `strlen` call is admitted for a readable, NUL-terminated C string. -/
theorem strlen_progress {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : strlenPre args m) :
    ∃ rv m' os', ext "strlen" args m os (.ok rv m' os') ∧ strlenPost args m rv m' os os' := by
  rcases hpre with ⟨b, off, len, rfl, hlen⟩
  refine ⟨.int .u64 (BitVec.ofNat 64 len), m, os, ?_, ?_⟩
  · exact (hc.strlen [.ptr b off] m os (.ok (.int .u64 (BitVec.ofNat 64 len)) m os)).mpr
      (Libc.ExtOk.strlen_ok b off len m os hlen)
  · exact Libc.ExtOk.strlen_ok b off len m os hlen

theorem strlen_noUB {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : strlenPre args m) :
    ¬ ext "strlen" args m os .ub := by
  intro hub
  rcases strlen_progress hc hpre with ⟨rv, m', os', hok, _⟩
  have hmodel : Libc.ExtStep "strlen" args m os .ub := (hc.strlen args m os .ub).mp hub
  exact hmodel ⟨rv, m', os', (hc.strlen args m os (.ok rv m' os')).mp hok⟩

theorem strlen_outcome {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (hok : ext "strlen" args m os (.ok rv m' os')) : strlenPost args m rv m' os os' := by
  have hmodel : Libc.ExtOk "strlen" args m os rv m' os' := by
    simpa [Libc.ExtStep] using (hc.strlen args m os (.ok rv m' os')).mp hok
  exact hmodel

/-- `free` admits null, or a base pointer for which the machine can release a
heap allocation.  Interior pointers and non-heap objects are excluded by the C
library contract itself. -/
theorem free_frame {m m' : Mem} {b : BlockId} (hfree : m.free b = some m') :
    FramePreserved m m' (fun x => x = b) := by
  unfold Mem.free at hfree
  cases hblk : m.blocks b with
  | none => simp [hblk] at hfree
  | some blk =>
    by_cases hheap : blk.kind = .heap
    · simp [hblk, hheap] at hfree
      cases hfree
      unfold FramePreserved
      constructor
      · intro x hsome hx
        by_cases hxb : x = b
        · subst x
          exact False.elim (hx rfl)
        · simp [hxb]
      · intro x other hnone hsome hx
        by_cases hxb : x = b
        · subst x
          simp [hblk] at hnone
        · simp [hxb, hnone] at hsome
    · simp [hblk, hheap] at hfree

theorem free_progress {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : freePre args m) :
    ∃ rv m' os', ext "free" args m os (.ok rv m' os') ∧ freePost args m rv m' os os' := by
  rcases hpre with hnull | ⟨b, mfree, hargs, hfree⟩
  · subst args
    exact ⟨.void, m, os, (hc.free [.null] m os (.ok .void m os)).mpr
      (Libc.ExtOk.free_null m os), Libc.ExtOk.free_null m os⟩
  · subst args
    exact ⟨.void, mfree, os, (hc.free [.ptr b 0] m os (.ok .void mfree os)).mpr
      (Libc.ExtOk.free_ok b m mfree os hfree),
      Libc.ExtOk.free_ok b m mfree os hfree⟩

theorem free_noUB {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : freePre args m) :
    ¬ ext "free" args m os .ub := by
  intro hub
  rcases free_progress hc hpre with ⟨rv, m', os', hok, _⟩
  have hmodel : Libc.ExtStep "free" args m os .ub := (hc.free args m os .ub).mp hub
  exact hmodel ⟨rv, m', os', (hc.free args m os (.ok rv m' os')).mp hok⟩

theorem free_outcome {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (hok : ext "free" args m os (.ok rv m' os')) : freePost args m rv m' os os' := by
  have hmodel : Libc.ExtOk "free" args m os rv m' os' := by
    simpa [Libc.ExtStep] using (hc.free args m os (.ok rv m' os')).mp hok
  exact hmodel

/-- A well-typed `malloc` request is admitted for every `size_t` value.  The
failure result is always possible, including requests larger than `PTRDIFF_MAX`.
-/
theorem malloc_progress {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : mallocPre args) :
    ∃ rv m' os', ext "malloc" args m os (.ok rv m' os') ∧ mallocPost args m rv m' os os' := by
  rcases hpre with ⟨n, rfl⟩
  refine ⟨.null, m, os, ?_, ?_⟩
  · exact (hc.malloc [.int .u64 (BitVec.ofNat 64 n)] m os (.ok .null m os)).mpr
      (by exact ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
  · exact ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩

theorem malloc_noUB {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : mallocPre args) :
    ¬ ext "malloc" args m os .ub := by
  intro hub
  have hmodel := (hc.malloc args m os .ub).mp hub
  rcases malloc_progress hc hpre with ⟨rv, m', os', hok, _⟩
  exact hmodel ⟨rv, m', os', (hc.malloc args m os (.ok rv m' os')).mp hok⟩

theorem malloc_outcome {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (hok : ext "malloc" args m os (.ok rv m' os')) : mallocPost args m rv m' os os' := by
  exact (hc.malloc args m os (.ok rv m' os')).mp hok

/-- A well-typed `calloc` request is admitted for all two `size_t` factors;
overflow and allocation failure are valid null-result outcomes. -/
theorem calloc_progress {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : callocPre args) :
    ∃ rv m' os', ext "calloc" args m os (.ok rv m' os') ∧ callocPost args m rv m' os os' := by
  rcases hpre with ⟨k, n, rfl⟩
  refine ⟨.null, m, os, ?_, ?_⟩
  · exact (hc.calloc [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)]
      m os (.ok .null m os)).mpr (by exact ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
  · exact ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩

theorem calloc_noUB {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : callocPre args) :
    ¬ ext "calloc" args m os .ub := by
  intro hub
  have hmodel := (hc.calloc args m os .ub).mp hub
  rcases calloc_progress hc hpre with ⟨rv, m', os', hok, _⟩
  exact hmodel ⟨rv, m', os', (hc.calloc args m os (.ok rv m' os')).mp hok⟩

theorem calloc_outcome {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (hok : ext "calloc" args m os (.ok rv m' os')) : callocPost args m rv m' os os' := by
  exact (hc.calloc args m os (.ok rv m' os')).mp hok

/-- `memcpy` requires valid readable/writable byte ranges and non-overlap, as
specified by C. Identical pointers are only admitted when the length is zero
under the helper's range relation; the external model's declared condition is
`ptrDisjointOrEq`. -/
theorem memcpy_progress {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : memcpyPre args m) :
    ∃ rv m' os', ext "memcpy" args m os (.ok rv m' os') ∧ memcpyPost args m rv m' os os' := by
  rcases hpre with ⟨bd, bs, od, os_, n, bytes, m', rfl, hdis, hrd, hwr⟩
  refine ⟨.ptr bd od, m', os, ?_, ?_⟩
  · exact (hc.memcpy _ m os (.ok (.ptr bd od) m' os)).mpr
      (Libc.ExtOk.memcpy_ok bd bs od os_ n bytes m m' os hdis hrd hwr)
  · exact Libc.ExtOk.memcpy_ok bd bs od os_ n bytes m m' os hdis hrd hwr

theorem memcpy_noUB {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : memcpyPre args m) :
    ¬ ext "memcpy" args m os .ub := by
  exact noUB_of_progress (hc.memcpy args m os) (by
    rcases memcpy_progress hc hpre with ⟨rv, m', os', hok, _⟩
    exact ⟨rv, m', os', hok⟩)

theorem memcpy_outcome {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (hok : ext "memcpy" args m os (.ok rv m' os')) : memcpyPost args m rv m' os os' := by
  simpa [memcpyPost, Libc.ExtStep] using (hc.memcpy args m os (.ok rv m' os')).mp hok

/-- `memchr` requires the machine model to have a defined bytewise search
result for the requested readable range. This models C's byte search without
requiring a terminator. -/
theorem memchr_progress {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : memchrPre args m) :
    ∃ rv m' os', ext "memchr" args m os (.ok rv m' os') ∧ memchrPost args m rv m' os os' := by
  rcases hpre with ⟨b, off, c, n, ret, origin, rfl, hres, hbound⟩
  have hn : BitVec.ofNat 64 n.toNat = n := by
    rw [BitVec.ofNat_toNat]
    change BitVec.setWidth IntKind.u64.bits n = n
    exact BitVec.setWidth_eq n
  let rv := Libc.memchrResult origin ret
  have hmodel : Libc.ExtOk "memchr" [.ptr b off origin, .int .i32 c, .int .u64 n] m os rv m os := by
    simpa [hn, rv] using Libc.ExtOk.memchr_ok b off c n.toNat ret m os hres origin hbound
  refine ⟨rv, m, os, ?_, ?_⟩
  · exact (hc.memchr _ m os (.ok rv m os)).mpr
      hmodel
  · exact hmodel

theorem memchr_noUB {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : memchrPre args m) :
    ¬ ext "memchr" args m os .ub := by
  exact noUB_of_progress (hc.memchr args m os) (by
    rcases memchr_progress hc hpre with ⟨rv, m', os', hok, _⟩
    exact ⟨rv, m', os', hok⟩)

theorem memchr_outcome {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (hok : ext "memchr" args m os (.ok rv m' os')) : memchrPost args m rv m' os os' := by
  simpa [memchrPost, Libc.ExtStep] using (hc.memchr args m os (.ok rv m' os')).mp hok

theorem CoreLibcContracts.coreHandlerWithRealloc :
    CoreLibcContracts coreHandlerWithRealloc := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro args m os out
    rfl
  · intro args m os out
    rfl
  · intro args m os out
    rfl
  · intro args m os out
    rfl
  · intro args m os out
    rfl
  · intro args m os out
    rfl

theorem ReallocContracts.coreHandlerWithRealloc :
    ReallocContracts coreHandlerWithRealloc := by
  refine ⟨?_⟩
  intro args m os out
  rfl

theorem realloc_progress {ext : ExtHandler} (hc : ReallocContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : reallocPre args m) :
    ∃ rv m' os', ext "realloc" args m os (.ok rv m' os') ∧
      reallocPost args m os rv m' os' := by
  rcases hpre with ⟨n, rfl⟩ | ⟨b, n, blk, rfl, hblk, hheap⟩
  · refine ⟨.null, m, os, ?_, ?_⟩
    exact (hc.realloc [.null, .int .u64 n] m os (.ok .null m os)).mpr
      ⟨rfl, Or.inl ⟨Or.inl (ReallocOk.nullFailure n m), rfl⟩⟩
    exact ⟨rfl, Or.inl ⟨Or.inl (ReallocOk.nullFailure n m), rfl⟩⟩
  · by_cases hn : n.toNat = 0
    · have hn0 : n = (0 : BitVec 64) := BitVec.eq_of_toNat_eq hn
      subst n
      obtain ⟨m', hfree⟩ : ∃ m', m.free b = some m' := by
        simp [Mem.free, hblk, hheap]
      refine ⟨.null, m', os, ?_, ?_⟩
      exact (hc.realloc [.ptr b 0, .int .u64 0] m os (.ok .null m' os)).mpr
        ⟨rfl, Or.inl ⟨Or.inl (ReallocOk.zeroSize b blk m m' hblk hheap hfree), rfl⟩⟩
      exact ⟨rfl, Or.inl ⟨Or.inl (ReallocOk.zeroSize b blk m m' hblk hheap hfree), rfl⟩⟩
    · have hnpos : 0 < n.toNat := Nat.pos_of_ne_zero hn
      refine ⟨.null, m, os, ?_, ?_⟩
      exact (hc.realloc [.ptr b 0, .int .u64 n] m os (.ok .null m os)).mpr
        ⟨rfl, Or.inl ⟨Or.inl (ReallocOk.failure b n hnpos blk m hblk hheap), rfl⟩⟩
      exact ⟨rfl, Or.inl ⟨Or.inl (ReallocOk.failure b n hnpos blk m hblk hheap), rfl⟩⟩

theorem realloc_noUB {ext : ExtHandler} (hc : ReallocContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : reallocPre args m) :
    ¬ ext "realloc" args m os .ub := by
  intro hub
  have hmodel := (hc.realloc args m os .ub).mp hub
  rcases realloc_progress hc hpre with ⟨rv, m', os', hok, _⟩
  exact hmodel ⟨rv, m', os', (hc.realloc args m os (.ok rv m' os')).mp hok⟩

theorem realloc_outcome {ext : ExtHandler} (hc : ReallocContracts ext)
    {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (hok : ext "realloc" args m os (.ok rv m' os')) : reallocPost args m os rv m' os' := by
  exact (hc.realloc args m os (.ok rv m' os')).mp hok


end Libpsl.External
