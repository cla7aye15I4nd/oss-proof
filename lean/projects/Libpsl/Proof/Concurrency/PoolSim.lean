import Libpsl.Proof.Concurrency.PoolMem
import Libpsl.Proof.Psl.Sep.QueryApi
import C99.Threads

/-!
# Multi-Thread Pool Backward Simulation (`Libpsl.Proof.Concurrency.PoolSim`)

Lifts `PoolMemSim` from `PoolMem.lean` to full `C99.Sem.Step` and `C99.Sem.ThreadPool.Step`
simulation for an arbitrary finite reader pool running concurrent read-only `libpsl` queries
under `Libpsl.External.RuntimeContracts`:

1. `pureQueryExt` & `pureQueryExt_is_pure`: pure shadow external handler matching `PureQueryExt`.
2. `PoolMemSim.ext_sim`: simulates every real external call in `queryExtSyms` (including `malloc`
   errno-failure writes into thread-local `os.errnoBlk ∈ hidden0`) against the safe shadow
   execution under `restrictExt pureQueryExt queryExtSyms`.
3. `pool_thread_step_sim`: single-thread backward simulation for ALL 10 constructors of `Sem.Step`,
   ruling out UB (`det_ub`, `localDecl_ub`, `call_internal_ub`, `call_ext_ub`, `call_ext .ub`,
   `readUndefInt`) and classifying memory effects cleanly into either non-allocating writes/frees
   on `hidden0 ∪ own(i)` or pure fresh allocations in `[mr.nextBlock, mr'.nextBlock)`.
4. `PoolInv`, `pool_init_inv`, `pool_step_preserves_inv`, `pool_star_sim`: full interleaving
   invariant over `Star (ThreadPool.Step prog strictPointerConfig ext) start finish`, yielding:
   - `(∀ i, finish.threads i ≠ .ub)`,
   - `(∀ r, r < m.nextBlock → ¬ hidden0 r → finish.memory.blocks r = m.blocks r)`, and
   - for every returned thread `i`, a matching solo shadow return with `ret = mapVal π' ret_s`,
     `os'.errnoBlk = (os i).errnoBlk`, and `PoolMemSim m.nextBlock π' ... ms' finish.memory`.
-/

namespace Libpsl.Proof.Concurrency

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec Libpsl.External Libpsl.Proof.Psl

/-! ## 1. Pure Shadow External Handler (`pureQueryExt`) -/

/-- Pure shadow external handler matching `PureQueryExt` (`Libc.ExtStep` + `Strings.StringOutcome`,
never touching `errno` on `malloc` failure). -/
def pureQueryExt : ExtHandler := fun sym args m os out =>
  match sym with
  | "malloc" | "free" | "strlen" | "memcpy" | "memchr" => Libc.ExtStep sym args m os out
  | "strchr" | "strcmp" | "strcpy" | "strstr" | "strncmp" | "atoi" =>
      Strings.StringOutcome sym args m os out
  | _ => out = .ub

theorem pureQueryExt_is_pure : PureQueryExt pureQueryExt where
  malloc := fun _ _ _ _ => Iff.rfl
  free := fun _ _ _ _ => Iff.rfl
  strlen := fun _ _ _ _ => Iff.rfl
  memcpy := fun _ _ _ _ => Iff.rfl
  memchr := fun _ _ _ _ => Iff.rfl
  strings := {
    strchr := fun _ _ _ _ => Iff.rfl
    strcmp := fun _ _ _ _ => Iff.rfl
    strcpy := fun _ _ _ _ => Iff.rfl
    strstr := fun _ _ _ _ => Iff.rfl
    strncmp := fun _ _ _ _ => Iff.rfl
    atoi := fun _ _ _ _ => Iff.rfl
  }

/-- Restricted shadow external handler (only the 9 `queryExtSyms` are permitted; everything else is
immediate UB). -/
abbrev shadowQueryExt : ExtHandler := restrictExt pureQueryExt queryExtSyms

/-! ## 2. String & Comparison Transport under `PoolMemSim` -/

private theorem opt_bind_eq_some' {α β : Type} {o : Option α} {f : α → Option β} {y : β} :
    (o >>= f) = some y ↔ ∃ x, o = some x ∧ f x = some y := by
  cases o <;> simp

private theorem opt_guard_bind_eq_some' {β : Type} {c : Bool} {f : Unit → Option β} {y : β} :
    (guard c >>= f) = some y ↔ c = true ∧ f () = some y := by
  cases c <;> simp [guard, failure, pure]

private theorem opt_guard_true' {c : Bool} (h : c = true) : (guard c : Option Unit) = some () := by
  simp [guard, h, pure]

private theorem opt_guardP_bind_eq_some {β : Type} {P : Prop} [Decidable P] {f : Unit → Option β} {y : β} :
    ((guard P : Option Unit) >>= f) = some y ↔ P ∧ f () = some y := by
  by_cases h : P <;> simp [guard, h, failure, pure]

private theorem opt_guardP_true {P : Prop} [Decidable P] (h : P) : (guard P : Option Unit) = some () := by
  simp [guard, h, pure]

private theorem opt_bind_some' {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

private theorem allConcreteBytes_of_ref_eq {π : BlockPerm} :
    ∀ {xs ys : List MemByte} {bs : List UInt8},
    BytesRef π xs ys →
    Libc.allConcreteBytes xs = some bs →
    Libc.allConcreteBytes ys = some bs
  | [], [], _, .nil, h => h
  | x :: xs, y :: ys, bs, .cons hxy htl, h => by
    cases x with
    | byte u =>
      have hy : y = .byte u := byteRefines_byte hxy
      subst hy
      simp only [Libc.allConcreteBytes, bind, Option.bind, pure, Pure.pure] at h ⊢
      cases hc : Libc.allConcreteBytes xs with
      | none => rw [hc] at h; cases h
      | some rest =>
        rw [hc] at h; cases h
        rw [allConcreteBytes_of_ref_eq htl hc]
    | _ => simp [Libc.allConcreteBytes] at h

theorem PoolMemSim.cStringBytes_eq {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms mr : Mem} (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {off : Int64}
    {bytes : List UInt8} (h : Strings.CStringBytes ms b off = some bytes) :
    Strings.CStringBytes mr (π b) off = some bytes := by
  unfold Strings.CStringBytes at h ⊢
  rw [opt_bind_eq_some'] at h; obtain ⟨len, hlen, h⟩ := h
  rw [opt_bind_eq_some'] at h; obtain ⟨raw, hraw, h⟩ := h
  rw [opt_bind_eq_some'] at h; obtain ⟨bs, hconc, h⟩ := h
  rw [opt_guardP_bind_eq_some] at h; obtain ⟨hlenEq, h⟩ := h
  rw [opt_guardP_bind_eq_some] at h; obtain ⟨hlast, h⟩ := h
  cases h
  obtain ⟨rraw, hrraw, href, _⟩ := hsim.readBytes hraw
  rw [hsim.strlenAt_eq hlen, opt_bind_some', hrraw, opt_bind_some',
    allConcreteBytes_of_ref_eq href hconc, opt_bind_some',
    opt_guardP_true hlenEq, opt_bind_some', opt_guardP_true hlast, opt_bind_some']
  rfl

theorem PoolMemSim.comparisonByte_eq {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms mr : Mem} (hsim : PoolMemSim N π hidden ms mr) {b : BlockId} {off : Int64} {i : Nat}
    {u : UInt8} (h : Strings.comparisonByte ms b off i = some u) :
    Strings.comparisonByte mr (π b) off i = some u := by
  unfold Strings.comparisonByte at h ⊢
  cases hb : ms.blocks b with
  | none => rw [hb] at h; cases h
  | some sblk =>
    rw [hb] at h
    obtain ⟨_, rblk, hrb, hrel⟩ := hsim.blocks_some hb
    rw [opt_bind_some'] at h
    rw [opt_guard_bind_eq_some'] at h; obtain ⟨hin, h⟩ := h
    rw [hrb, opt_bind_some', opt_guard_true' (by rw [hrel.inBounds_eq]; exact hin), opt_bind_some']
    cases hbi : sblk.bytes (off.toInt.toNat + i) with
    | byte v =>
      rw [hbi] at h; cases h
      have hri : rblk.bytes (off.toInt.toNat + i) = .byte u :=
        byteRefines_byte (hbi ▸ hrel.bytes_ref _)
      rw [hri]; rfl
    | _ => rw [hbi] at h; cases h

theorem PoolMemSim.strncmpAt_eq {N : Nat} {π : BlockPerm} {hidden : BlockId → Prop}
    {ms mr : Mem} (hsim : PoolMemSim N π hidden ms mr) {b1 b2 : BlockId} {o1 o2 : Int64} :
    ∀ (i n : Nat) {r : Int32},
    Strings.strncmpAt ms b1 b2 o1 o2 i n = some r →
    Strings.strncmpAt mr (π b1) (π b2) o1 o2 i n = some r
  | _, 0, _, h => h
  | i, n + 1, r, h => by
    unfold Strings.strncmpAt at h ⊢
    rw [opt_bind_eq_some'] at h; obtain ⟨x, hx, h⟩ := h
    rw [opt_bind_eq_some'] at h; obtain ⟨y, hy, h⟩ := h
    rw [hsim.comparisonByte_eq hx, opt_bind_some', hsim.comparisonByte_eq hy, opt_bind_some']
    by_cases h1 : x < y
    · simp only [h1, ↓reduceIte] at h ⊢; exact h
    · simp only [h1, ↓reduceIte] at h ⊢
      by_cases h2 : y < x
      · simp only [h2, ↓reduceIte] at h ⊢; exact h
      · simp only [h2, ↓reduceIte] at h ⊢
        by_cases h3 : (x == 0) = true
        · simp only [h3, ↓reduceIte] at h ⊢; exact h
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact hsim.strncmpAt_eq (i + 1) n h

private theorem ptrDisjointOrEq_map {π : BlockPerm} {b1 b2 : BlockId} {o1 o2 : Int64} {n : Nat}
    (h : Libc.ptrDisjointOrEq b1 o1 b2 o2 n = true) :
    Libc.ptrDisjointOrEq (π b1) o1 (π b2) o2 n = true := by
  unfold Libc.ptrDisjointOrEq at h ⊢
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h ⊢
  rcases h with (hne | hle1) | hle2
  · exact .inl (.inl (fun heq => hne (π.inj heq)))
  · exact .inl (.inr hle1)
  · exact .inr hle2

private theorem readBytes_len_lt_limit {m : Mem} {b : BlockId} {off : Int64} {n : Nat}
    {bs : List MemByte} (h : m.readBytes b off n = some bs) : n < ptrDiffLimit := by
  unfold Mem.readBytes at h
  cases hb : m.blocks b with
  | none => rw [hb] at h; cases h
  | some blk =>
    rw [hb, opt_bind_some'] at h
    rw [opt_guard_bind_eq_some'] at h
    have hin := inBounds_iff.mp h.1
    have hlt := blk.sizeLt
    omega

private theorem nat_eq_of_ofNat64_eq_lt {n1 n2 : Nat}
    (h1 : n1 < ptrDiffLimit) (h2 : n2 < ptrDiffLimit)
    (heq : BitVec.ofNat 64 n1 = BitVec.ofNat 64 n2) : n1 = n2 := by
  have h1' : n1 < 2 ^ 64 := Nat.lt_trans h1 (by decide)
  have h2' : n2 < 2 ^ 64 := Nat.lt_trans h2 (by decide)
  have ht := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at ht
  exact ht

private theorem memchrStep_valIn {m : Mem} {b : BlockId} {off : Int64} {c : UInt8} {n : Nat}
    {ret : Val} (h : Libc.memchrStep m b off c n = some ret) :
    ValIn (· < m.nextBlock) ret := by
  unfold Libc.memchrStep at h
  cases hb : m.blocks b with
  | none => rw [hb] at h; cases h
  | some blk =>
    rw [hb, opt_bind_some'] at h
    rw [opt_guard_bind_eq_some'] at h
    have hblt : b < m.nextBlock := lt_nextBlock_of_some hb
    have hgo : ∀ k i, k = n - i →
        Libc.memchrStep.go b off c n blk off.toInt.toNat i = some ret →
        ValIn (· < m.nextBlock) ret := by
      intro k
      induction k with
      | zero =>
        intro i hk hg
        unfold Libc.memchrStep.go at hg
        have hge : ¬ (i < n) := by omega
        simp only [hge, ↓reduceDIte, Option.some.injEq] at hg; subst hg; trivial
      | succ k ih =>
        intro i hk hg
        unfold Libc.memchrStep.go at hg
        have hlt : i < n := by omega
        simp only [hlt, ↓reduceDIte] at hg
        cases hbi : blk.bytes (off.toInt.toNat + i) with
        | byte u =>
          rw [hbi] at hg
          by_cases he : (u == c) = true
          · simp only [he, ↓reduceIte, Option.some.injEq] at hg; subst hg; exact hblt
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hg
            exact ih (i + 1) (by omega) hg
        | _ => rw [hbi] at hg; cases hg
    exact hgo n 0 (Nat.sub_zero n).symm h.2

private theorem writeBytes_live' {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    (hw : m.writeBytes b off bs = some m') : (m.blocks b).isSome = true := by
  unfold Mem.writeBytes at hw
  split at hw
  · cases hw
  · next blk hb => rw [hb]; rfl

private theorem writeBytes_nextBlock_eq {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    (hw : m.writeBytes b off bs = some m') : m'.nextBlock = m.nextBlock := by
  unfold Mem.writeBytes at hw
  split at hw
  · cases hw
  · split at hw
    · cases hw; rfl
    · cases hw

private theorem free_live' {m m' : Mem} {b : BlockId} (hf : m.free b = some m') :
    (m.blocks b).isSome = true := by
  unfold Mem.free at hf
  cases hb : m.blocks b with
  | none => simp [hb] at hf
  | some blk => rfl

private theorem free_nextBlock_eq {m m' : Mem} {b : BlockId} (hf : m.free b = some m') :
    m'.nextBlock = m.nextBlock := by
  unfold Mem.free at hf
  cases hb : m.blocks b with
  | none => simp [hb] at hf
  | some blk =>
    simp only [hb] at hf
    by_cases hk : (blk.kind == AllocKind.heap) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hf; subst hf; rfl
    · simp [hk] at hf

private theorem extOk_strlen_inv {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (h : Libc.ExtOk "strlen" args m os rv m' os') :
    ∃ b off len, args = [.ptr b off] ∧ rv = .int .u64 (BitVec.ofNat 64 len) ∧
      m' = m ∧ os' = os ∧ m.strlenAt b off = some len := by
  generalize hfn : "strlen" = fn at h
  cases h with
  | strlen_ok b off len _ _ hlen => exact ⟨b, off, len, rfl, rfl, rfl, rfl, hlen⟩
  | lseek_ok _ hls => exfalso; rcases hls with h1 | h1 <;> rw [← hfn] at h1 <;> simp at h1
  | printf_zero _ hpr | printf_ok _ hpr => exfalso; rcases hpr with h1 | h1 <;> rw [← hfn] at h1 <;> simp at h1
  | _ => simp at hfn

private theorem extOk_memcpy_inv {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (h : Libc.ExtOk "memcpy" args m os rv m' os') :
    ∃ bd bs od os_ n bytes, args = [.ptr bd od, .ptr bs os_, .int .u64 (BitVec.ofNat 64 n)] ∧
      rv = .ptr bd od ∧ os' = os ∧ Libc.ptrDisjointOrEq bd od bs os_ n = true ∧
      m.readBytes bs os_ n = some bytes ∧ m.writeBytes bd od bytes = some m' := by
  generalize hfn : "memcpy" = fn at h
  cases h with
  | memcpy_ok bd bs od os_ n bytes _ _ _ hdis hrd hwr =>
      exact ⟨bd, bs, od, os_, n, bytes, rfl, rfl, rfl, hdis, hrd, hwr⟩
  | lseek_ok _ hls => exfalso; rcases hls with h1 | h1 <;> rw [← hfn] at h1 <;> simp at h1
  | printf_zero _ hpr | printf_ok _ hpr => exfalso; rcases hpr with h1 | h1 <;> rw [← hfn] at h1 <;> simp at h1
  | _ => simp at hfn

private theorem extOk_memchr_inv {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (h : Libc.ExtOk "memchr" args m os rv m' os') :
    ∃ b off c n, args = [.ptr b off, .int .i32 c, .int .u64 (BitVec.ofNat 64 n)] ∧
      m' = m ∧ os' = os ∧ Libc.memchrStep m b off (UInt8.ofNat (c.toNat % 256)) n = some rv := by
  generalize hfn : "memchr" = fn at h
  cases h with
  | memchr_ok b off c n ret _ _ hmc => exact ⟨b, off, c, n, rfl, rfl, rfl, hmc⟩
  | lseek_ok _ hls => exfalso; rcases hls with h1 | h1 <;> rw [← hfn] at h1 <;> simp at h1
  | printf_zero _ hpr | printf_ok _ hpr => exfalso; rcases hpr with h1 | h1 <;> rw [← hfn] at h1 <;> simp at h1
  | _ => simp at hfn

private theorem extOk_free_inv {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (h : Libc.ExtOk "free" args m os rv m' os') :
    (args = [.null] ∧ rv = .void ∧ m' = m ∧ os' = os) ∨
    (∃ b, args = [.ptr b 0] ∧ rv = .void ∧ os' = os ∧ m.free b = some m') := by
  generalize hfn : "free" = fn at h
  cases h with
  | free_null => exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | free_ok b _ _ _ hf => exact .inr ⟨b, rfl, rfl, rfl, hf⟩
  | lseek_ok _ hls => exfalso; rcases hls with h1 | h1 <;> rw [← hfn] at h1 <;> simp at h1
  | printf_zero _ hpr | printf_ok _ hpr => exfalso; rcases hpr with h1 | h1 <;> rw [← hfn] at h1 <;> simp at h1
  | _ => simp at hfn

private theorem extOk_malloc_inv {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (h : Libc.ExtOk "malloc" args m os rv m' os') :
    (∃ n, args = [.int .u64 (BitVec.ofNat 64 n)] ∧ rv = .null ∧ m' = m ∧ os' = os) ∨
    (∃ (n : Nat) (hsz : n < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0) (bid : BlockId),
      args = [.int .u64 (BitVec.ofNat 64 n)] ∧ rv = .ptr bid 0 ∧ os' = os ∧
      m.alloc n 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba = (bid, m')) := by
  generalize hfn : "malloc" = fn at h
  cases h with
  | malloc_null n => exact .inl ⟨n, rfl, rfl, rfl, rfl⟩
  | malloc_ok n hsz base hba _ _ bid _ halloc => exact .inr ⟨n, hsz, base, hba, bid, rfl, rfl, rfl, halloc⟩
  | lseek_ok _ hls => exfalso; rcases hls with h1 | h1 <;> rw [← hfn] at h1 <;> simp at h1
  | printf_zero _ hpr | printf_ok _ hpr => exfalso; rcases hpr with h1 | h1 <;> rw [← hfn] at h1 <;> simp at h1
  | _ => simp at hfn

private theorem stringStep_strchr_inv {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (h : Strings.StringStep "strchr" args m os rv m' os') :
    ∃ b off c bytes, args = [.ptr b off, .int .i32 c] ∧ m' = m ∧ os' = os ∧
      Strings.CStringBytes m b off = some bytes ∧
      Libc.memchrStep m b off (UInt8.ofNat (c.toNat % 256)) (bytes.length + 1) = some rv := by
  generalize hfn : "strchr" = fn at h
  cases h with
  | strchr b off c bytes _ _ ret hcs hmc => exact ⟨b, off, c, bytes, rfl, rfl, rfl, hcs, hmc⟩
  | _ => simp at hfn

private theorem stringStep_strcmp_inv {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (h : Strings.StringStep "strcmp" args m os rv m' os') :
    ∃ b1 b2 o1 o2 a b r, args = [.ptr b1 o1, .ptr b2 o2] ∧
      rv = .int .i32 r.toBitVec ∧ m' = m ∧ os' = os ∧
      Strings.CStringBytes m b1 o1 = some a ∧ Strings.CStringBytes m b2 o2 = some b ∧
      Strings.sameSign r (Strings.strcmpBytes a b) := by
  generalize hfn : "strcmp" = fn at h
  cases h with
  | strcmp b1 b2 o1 o2 a b _ _ r h1 h2 hs => exact ⟨b1, b2, o1, o2, a, b, r, rfl, rfl, rfl, rfl, h1, h2, hs⟩
  | _ => simp at hfn

private theorem stringStep_strncmp_inv {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (h : Strings.StringStep "strncmp" args m os rv m' os') :
    ∃ b1 b2 o1 o2 n expected r, args = [.ptr b1 o1, .ptr b2 o2, .int .u64 n] ∧
      rv = .int .i32 r.toBitVec ∧ m' = m ∧ os' = os ∧
      Strings.strncmpAt m b1 b2 o1 o2 0 n.toNat = some expected ∧
      Strings.sameSign r expected := by
  generalize hfn : "strncmp" = fn at h
  cases h with
  | strncmp b1 b2 o1 o2 n exp r _ _ hrd hs => exact ⟨b1, b2, o1, o2, n, exp, r, rfl, rfl, rfl, rfl, hrd, hs⟩
  | _ => simp at hfn

private theorem strcpyStep_inv {args : List Val} {m m' : Mem} {os os' : OSState} {rv : Val}
    (h : Strings.StrcpyStep args m os rv m' os') :
    ∃ bd bs od os_ bytes, args = [.ptr bd od, .ptr bs os_] ∧
      rv = .ptr bd od ∧ os' = os ∧
      Strings.CStringBytes m bs os_ = some bytes ∧
      C99.Spec.Writable m (.ptr bd od) (bytes.length + 1) ∧
      (bd ≠ bs ∨ od.toInt + (bytes.length + 1 : Nat) ≤ os_.toInt ∨
        os_.toInt + (bytes.length + 1 : Nat) ≤ od.toInt) ∧
      m.writeBytes bd od ((bytes ++ [0]).map MemByte.byte) = some m' ∧
      FramePreserved m m' (fun b => b = bd) := by
  cases h with
  | copy bd bs od os_ bytes _ _ _ hcs hw hdis hwr hfr =>
      exact ⟨bd, bs, od, os_, bytes, rfl, rfl, rfl, hcs, hw, hdis, hwr, hfr⟩

/-! ## 3. External-Call Simulation (`PoolMemSim.ext_sim`) -/

/-- Outcome of simulating one external call under `PoolMemSim`: either no new blocks are allocated
(and only `hidden0` or owned shadow blocks `π b` with `N ≤ b` and `¬ hidden (π b)` change), or
a single fresh heap block is allocated (`malloc_ok`). -/
def PoolExtEffect (N : Nat) (π : BlockPerm) (hidden0 hidden : BlockId → Prop)
    (ms mr mr' : Mem) (π' : BlockPerm) : Prop :=
  (π' = π ∧ mr'.nextBlock = mr.nextBlock ∧
    (∀ r, mr'.blocks r ≠ mr.blocks r → hidden0 r ∨ ∃ b, r = π b ∧ N ≤ b ∧ ¬ hidden (π b)) ∧
    (∀ r, r < N → ¬ hidden0 r → mr'.blocks r = mr.blocks r)) ∨
  (π' = π.redirect ms.nextBlock mr.nextBlock ∧ mr'.nextBlock = mr.nextBlock + 1 ∧
    (∀ r, r < mr.nextBlock → mr'.blocks r = mr.blocks r) ∧
    (∀ r, r < N → mr'.blocks r = mr.blocks r))

/-- Backward simulation of an external call under `PoolMemSim`: given that the shadow state cannot
immediately reach `.ub` via `shadowQueryExt`, the real call under `RuntimeContracts` (`CoreLibc` +
`Strings`) cannot produce `.ub`, and every `.ok` transition is matched by a `shadowQueryExt` step
preserving `PoolMemSim`, `os_r.errnoBlk`, and `PoolExtEffect`. -/
theorem PoolMemSim.ext_sim {N : Nat} {π : BlockPerm} {hidden0 hidden : BlockId → Prop}
    {ms mr : Mem} {os_s os_r : OSState} {ext : ExtHandler}
    {sym : String} {coerced : List Val} {out : ExtOutcome}
    (hsim : PoolMemSim N π hidden ms mr)
    (hCore : CoreLibcContracts ext) (hStr : Strings.StringsContracts ext)
    (hsub : ∀ r, hidden0 r → hidden r)
    (herrnoHid : hidden0 os_r.errnoBlk)
    (hcoIn : ∀ v ∈ coerced, ValIn (· < ms.nextBlock) v)
    (hShadowNoUb : ¬ shadowQueryExt sym coerced ms os_s .ub)
    (hReal : ext sym (coerced.map (mapVal π)) mr os_r out) :
    ∃ rv_r mr' os_r' rv_s ms' os_s' π',
      out = .ok rv_r mr' os_r' ∧
      shadowQueryExt sym coerced ms os_s (.ok rv_s ms' os_s') ∧
      rv_r = mapVal π' rv_s ∧
      os_r'.errnoBlk = os_r.errnoBlk ∧
      ValIn (· < ms'.nextBlock) rv_s ∧
      (∀ b, b < ms.nextBlock → π' b = π b) ∧
      ms.nextBlock ≤ ms'.nextBlock ∧
      PoolMemSim N π' hidden ms' mr' ∧
      PoolExtEffect N π hidden0 hidden ms mr mr' π' := by
  have hmem : sym ∈ queryExtSyms := by
    by_cases hm : sym ∈ queryExtSyms
    · exact hm
    · exfalso; apply hShadowNoUb; simp [shadowQueryExt, restrictExt, hm]
  have hPureNoUb : ¬ pureQueryExt sym coerced ms os_s .ub := by
    intro hub; apply hShadowNoUb; unfold shadowQueryExt; rwa [restrictExt_mem _ _ hmem]
  have hlift : ∀ {rv_s ms' os_s'}, pureQueryExt sym coerced ms os_s (.ok rv_s ms' os_s') →
      shadowQueryExt sym coerced ms os_s (.ok rv_s ms' os_s') := fun h => by
    unfold shadowQueryExt; rwa [restrictExt_mem _ _ hmem]
  have hnoopEff : PoolExtEffect N π hidden0 hidden ms mr mr π :=
    .inl ⟨rfl, rfl, fun _ h => absurd rfl h, fun _ _ _ => rfl⟩
  simp only [queryExtSyms, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `"strlen"`
    have hex : ∃ rv_s ms' os_s', Libc.ExtOk "strlen" coerced ms os_s rv_s ms' os_s' :=
      Classical.byContradiction fun hne => hPureNoUb hne
    obtain ⟨rv_s, ms', os_s', hokS⟩ := hex
    obtain ⟨b, off, len, rfl, _, _, _, hlen⟩ := extOk_strlen_inv hokS
    have hlenR := hsim.strlenAt_eq hlen
    have hrealStep := (hCore.strlen _ _ _ _).mp hReal
    cases out with
    | ub => exact absurd ⟨_, _, _, .strlen_ok (π b) off len mr os_r hlenR⟩ hrealStep
    | ok rv_r mr' os_r' =>
      obtain ⟨br, offr, lenr, hargR, rfl, hmrEq, hosEq, hlenR'⟩ := extOk_strlen_inv hrealStep
      subst mr' os_r'
      simp only [List.map_cons, List.map_nil, mapVal, List.cons.injEq, Val.ptr.injEq, and_true] at hargR
      obtain ⟨rfl, rfl⟩ := hargR
      rw [hlenR, Option.some.injEq] at hlenR'; subst lenr
      exact ⟨_, mr, os_r, _, ms, os_s, π, rfl,
        hlift (.strlen_ok b off len ms os_s hlen), rfl, rfl, trivial,
        fun _ _ => rfl, Nat.le_refl _, hsim, hnoopEff⟩
  · -- `"strchr"`
    have hex : ∃ rv_s ms' os_s', Strings.StringStep "strchr" coerced ms os_s rv_s ms' os_s' :=
      Classical.byContradiction fun hne => hPureNoUb (by simpa [pureQueryExt, Strings.StringOutcome] using hne)
    obtain ⟨rv_s, ms', os_s', hokS⟩ := hex
    obtain ⟨b, off, c, bytes, rfl, _, _, hcs, hmc⟩ := stringStep_strchr_inv hokS
    have hcsR := hsim.cStringBytes_eq hcs
    have hmcR := hsim.memchrStep_eq hmc
    have hrealStep := (hStr.strchr _ _ _ _).mp hReal
    cases out with
    | ub =>
      have hubR : ¬ ∃ ret m' os', Strings.StringStep "strchr" ([Val.ptr b off, Val.int .i32 c].map (mapVal π)) mr os_r ret m' os' := by
        simpa [Strings.StringOutcome] using hrealStep
      exact absurd ⟨mapVal π rv_s, mr, os_r, Strings.StringStep.strchr (π b) off c bytes mr os_r (mapVal π rv_s) hcsR hmcR⟩ hubR
    | ok rv_r mr' os_r' =>
      have hstepR : Strings.StringStep "strchr" ([Val.ptr b off, Val.int .i32 c].map (mapVal π)) mr os_r rv_r mr' os_r' := by
        simpa [Strings.StringOutcome] using hrealStep
      obtain ⟨br, offr, cr, bytesr, hargR, hmrEq, hosEq, hcsR', hmcR'⟩ := stringStep_strchr_inv hstepR
      subst mr' os_r'
      simp only [List.map_cons, List.map_nil, mapVal, List.cons.injEq, Val.ptr.injEq, Val.int.injEq,
        heq_eq_eq, true_and, and_true] at hargR
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hargR
      rw [hcsR, Option.some.injEq] at hcsR'; subst bytesr
      rw [hmcR, Option.some.injEq] at hmcR'; subst rv_r
      exact ⟨mapVal π rv_s, mr, os_r, rv_s, ms, os_s, π, rfl,
        hlift (by simpa [pureQueryExt, Strings.StringOutcome] using Strings.StringStep.strchr b off c bytes ms os_s rv_s hcs hmc),
        rfl, rfl, memchrStep_valIn hmc, fun _ _ => rfl, Nat.le_refl _, hsim, hnoopEff⟩
  · -- `"memcpy"`
    have hex : ∃ rv_s ms' os_s', Libc.ExtOk "memcpy" coerced ms os_s rv_s ms' os_s' :=
      Classical.byContradiction fun hne => hPureNoUb hne
    obtain ⟨rv_s, ms', os_s', hokS⟩ := hex
    obtain ⟨bd, bs, od, os_, n, sbytes, rfl, _, _, hdis, hrd, hwr⟩ := extOk_memcpy_inv hokS
    obtain ⟨rbytes, hrdr, href, hbin⟩ := hsim.readBytes hrd
    obtain ⟨hgeD, mr1, hwrr, hsim1, hne1, _, hltN1, hnxt1⟩ := hsim.writeBytes_ref href hbin hwr
    have hdisR := ptrDisjointOrEq_map (π := π) hdis
    have hrealStep := (hCore.memcpy _ _ _ _).mp hReal
    cases out with
    | ub =>
      exact absurd ⟨_, _, _, .memcpy_ok (π bd) (π bs) od os_ n rbytes mr mr1 os_r hdisR hrdr hwrr⟩ hrealStep
    | ok rv_r mr' os_r' =>
      obtain ⟨bdr, bsr, odr, os_r_, nr, bytesr, hargR, rfl, hosEq, _, hrdr', hwrr'⟩ := extOk_memcpy_inv hrealStep
      subst os_r'
      simp only [List.map_cons, List.map_nil, mapVal, List.cons.injEq, Val.ptr.injEq, and_true] at hargR
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hbvVal⟩ := hargR
      have hbvEq : BitVec.ofNat 64 nr = BitVec.ofNat 64 n := by
        injection hbvVal with _ h2; exact h2.symm
      have hnEq : nr = n := nat_eq_of_ofNat64_eq_lt
        (readBytes_len_lt_limit hrdr') (readBytes_len_lt_limit hrd) hbvEq
      subst nr
      rw [hrdr, Option.some.injEq] at hrdr'; subst bytesr
      rw [hwrr, Option.some.injEq] at hwrr'; subst mr'
      have hnhD : ¬ hidden (π bd) := fun hh => by
        have hl := writeBytes_live' hwr; rw [hsim.hidden_none bd hh] at hl; simp at hl
      have hbdIn : bd < ms.nextBlock := hcoIn (.ptr bd od) (by simp)
      have hmsNxt : ms'.nextBlock = ms.nextBlock := writeBytes_nextBlock_eq hwr
      refine ⟨_, mr1, os_r, .ptr bd od, ms', os_s, π, rfl,
        hlift (.memcpy_ok bd bs od os_ n sbytes ms ms' os_s hdis hrd hwr),
        rfl, rfl, hmsNxt ▸ hbdIn, fun _ _ => rfl, hmsNxt ▸ Nat.le_refl _, hsim1,
        .inl ⟨rfl, hnxt1, fun r hdiff => .inr ⟨bd, Classical.byContradiction (fun hne => hdiff (hne1 r hne)), hgeD, hnhD⟩,
          fun r hlt _ => hltN1 r hlt⟩⟩
  · -- `"memchr"`
    have hex : ∃ rv_s ms' os_s', Libc.ExtOk "memchr" coerced ms os_s rv_s ms' os_s' :=
      Classical.byContradiction fun hne => hPureNoUb hne
    obtain ⟨rv_s, ms', os_s', hokS⟩ := hex
    obtain ⟨b, off, c, n, rfl, _, _, hmc⟩ := extOk_memchr_inv hokS
    have hmcR := hsim.memchrStep_eq hmc
    have hrealStep := (hCore.memchr _ _ _ _).mp hReal
    cases out with
    | ub => exact absurd ⟨_, _, _, .memchr_ok (π b) off c n (mapVal π rv_s) mr os_r hmcR⟩ hrealStep
    | ok rv_r mr' os_r' =>
      obtain ⟨br, offr, cr, nr, hargR, hmrEq, hosEq, hmcR'⟩ := extOk_memchr_inv hrealStep
      subst mr' os_r'
      simp only [List.map_cons, List.map_nil, mapVal, List.cons.injEq, Val.ptr.injEq, and_true] at hargR
      obtain ⟨⟨rfl, rfl⟩, hcVal, hbvVal⟩ := hargR
      have hcEq : cr = c := by injection hcVal with _ h2; exact h2.symm
      subst cr
      have hbvEq : BitVec.ofNat 64 nr = BitVec.ofNat 64 n := by
        injection hbvVal with _ h2; exact h2.symm
      have hnEq : nr = n := by
        have hlt1 : nr < ptrDiffLimit := by
          unfold Libc.memchrStep at hmcR'
          cases hmb : mr.blocks (π b) with
          | none => rw [hmb] at hmcR'; cases hmcR'
          | some blk =>
            rw [hmb, opt_bind_some'] at hmcR'
            rw [opt_guard_bind_eq_some'] at hmcR'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmcR'
            have := blk.sizeLt; omega
        have hlt2 : n < ptrDiffLimit := by
          unfold Libc.memchrStep at hmc
          cases hmb : ms.blocks b with
          | none => rw [hmb] at hmc; cases hmc
          | some blk =>
            rw [hmb, opt_bind_some'] at hmc
            rw [opt_guard_bind_eq_some'] at hmc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmc
            have := blk.sizeLt; omega
        exact nat_eq_of_ofNat64_eq_lt hlt1 hlt2 hbvEq
      subst nr
      rw [hmcR, Option.some.injEq] at hmcR'; subst rv_r
      exact ⟨_, mr, os_r, rv_s, ms, os_s, π, rfl,
        hlift (.memchr_ok b off c n rv_s ms os_s hmc), rfl, rfl, memchrStep_valIn hmc,
        fun _ _ => rfl, Nat.le_refl _, hsim, hnoopEff⟩
  · -- `"free"`
    have hex : ∃ rv_s ms' os_s', Libc.ExtOk "free" coerced ms os_s rv_s ms' os_s' :=
      Classical.byContradiction fun hne => hPureNoUb hne
    obtain ⟨rv_s, ms', os_s', hokS⟩ := hex
    rcases extOk_free_inv hokS with ⟨rfl, _, _, _⟩ | ⟨b, rfl, _, _, hfS⟩
    · have hrealStep := (hCore.free _ _ _ _).mp hReal
      cases out with
      | ub => exact absurd ⟨_, _, _, .free_null mr os_r⟩ hrealStep
      | ok rv_r mr' os_r' =>
        rcases extOk_free_inv hrealStep with ⟨_, rfl, hmrEq, hosEq⟩ | ⟨br, hargR, _⟩
        · subst mr' os_r'
          exact ⟨.void, mr, os_r, .void, ms, os_s, π, rfl, hlift (.free_null ms os_s),
            rfl, rfl, trivial, fun _ _ => rfl, Nat.le_refl _, hsim, hnoopEff⟩
        · simp [mapVal] at hargR
    · obtain ⟨hge, mr1, hfR, hsim1, hne1, _, hltN1, hnxt1⟩ := hsim.free hfS
      have hrealStep := (hCore.free _ _ _ _).mp hReal
      cases out with
      | ub => exact absurd ⟨_, _, _, .free_ok (π b) mr mr1 os_r hfR⟩ hrealStep
      | ok rv_r mr' os_r' =>
        rcases extOk_free_inv hrealStep with ⟨hargR, _⟩ | ⟨br, hargR, rfl, hosEq, hfR'⟩
        · simp [mapVal] at hargR
        · subst os_r'
          simp only [List.map_cons, List.map_nil, mapVal, List.cons.injEq, Val.ptr.injEq, and_true] at hargR
          obtain ⟨rfl, _⟩ := hargR
          rw [hfR, Option.some.injEq] at hfR'; subst mr'
          have hnh : ¬ hidden (π b) := fun hh => by
            have hl := free_live' hfS; rw [hsim.hidden_none b hh] at hl; simp at hl
          have hmsNxt : ms'.nextBlock = ms.nextBlock := free_nextBlock_eq hfS
          refine ⟨.void, mr1, os_r, .void, ms', os_s, π, rfl,
            hlift (.free_ok b ms ms' os_s hfS), rfl, rfl, trivial,
            fun _ _ => rfl, hmsNxt ▸ Nat.le_refl _, hsim1,
            .inl ⟨rfl, hnxt1, fun r hdiff => .inr ⟨b, Classical.byContradiction (fun hne => hdiff (hne1 r hne)), hge, hnh⟩,
              fun r hlt _ => hltN1 r hlt⟩⟩
  · -- `"malloc"`
    have hex : ∃ rv_s ms' os_s', Libc.ExtOk "malloc" coerced ms os_s rv_s ms' os_s' :=
      Classical.byContradiction fun hne => hPureNoUb hne
    obtain ⟨rv_s, ms', os_s', hokS⟩ := hex
    have harg : ∃ n : Nat, coerced = [.int .u64 (BitVec.ofNat 64 n)] := by
      rcases extOk_malloc_inv hokS with ⟨n, h1, _⟩ | ⟨n, _, _, _, _, h1, _⟩ <;> exact ⟨n, h1⟩
    obtain ⟨n, rfl⟩ := harg
    have hrealStep := (hCore.malloc _ _ _ _).mp hReal
    cases out with
    | ub =>
      exact absurd ⟨.null, mr, os_r, rfl, .inl ⟨rfl, .inl rfl⟩⟩ hrealStep
    | ok rv_r mr' os_r' =>
      obtain ⟨hosEq, hcase⟩ := hrealStep
      subst os_r'
      rcases hcase with ⟨rfl, hmrEq | ⟨herr, _⟩⟩ | ⟨br, off, rfl, hlib⟩
      · -- `malloc` returns `NULL`, unchanged memory
        subst mr'
        exact ⟨.null, mr, os_r, .null, ms, os_s, π, rfl, hlift (.malloc_null n ms os_s),
          rfl, rfl, trivial, fun _ _ => rfl, Nat.le_refl _, hsim, hnoopEff⟩
      · -- `malloc` returns `NULL` and writes `ENOMEM` to thread-local `os_r.errnoBlk ∈ hidden0`
        unfold Libc.writeErrno at herr
        have hnxt' : mr'.nextBlock = mr.nextBlock := writeBytes_nextBlock_eq herr
        have hneE : ∀ r, r ≠ os_r.errnoBlk → mr'.blocks r = mr.blocks r :=
          fun r hne => writeBytes_blocks_ne herr hne
        have hkeep : ∀ r, ¬ hidden r → mr'.blocks r = mr.blocks r :=
          fun r hnh => hneE r (fun heq => hnh (heq ▸ hsub _ herrnoHid))
        have hsim' : PoolMemSim N π hidden ms mr' :=
          hsim.frame_peer (hnxt' ▸ Nat.le_refl _) (fun _ h => h) (fun _ h => .inl h)
            (fun r hr => hnxt' ▸ hsim.hidden_lt r hr) hkeep
        refine ⟨.null, mr', os_r, .null, ms, os_s, π, rfl, hlift (.malloc_null n ms os_s),
          rfl, rfl, trivial, fun _ _ => rfl, Nat.le_refl _, hsim',
          .inl ⟨rfl, hnxt', fun r hdiff => .inl (Classical.byContradiction (fun hne => hdiff (hneE r (fun heq => hne (heq ▸ herrnoHid))))),
            fun r _ hnh0 => hneE r (fun heq => hnh0 (heq ▸ herrnoHid))⟩⟩
      · -- `malloc` allocates a fresh heap block `br`
        rcases extOk_malloc_inv hlib with ⟨_, _, hnull, _⟩ | ⟨nr, hsz, base, hba, bid, hargR, hptr, _, hallocR⟩
        · cases hnull
        · cases hptr
          simp only [List.map_cons, List.map_nil, mapVal, List.cons.injEq, and_true] at hargR
          let sa := ms.alloc nr 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba
          have hinit_eq : (fun _ : Nat => mapByte π MemByte.undef) = (fun _ : Nat => MemByte.undef) := rfl
          obtain ⟨hbs, hbr, _, hπBs, _, hagree, hsim1, hne1, _, hltN1⟩ :=
            hsim.alloc (init := fun _ => .undef) (fun _ => trivial) hsz (by decide) hba
              (bs := sa.1) (br := br) (ms' := sa.2) (mr' := mr') rfl (hinit_eq ▸ hallocR)
          have hmrNxt : mr'.nextBlock = mr.nextBlock + 1 := by
            have hm' : mr' = (mr.alloc nr 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba).2 :=
              (congrArg Prod.snd hallocR).symm
            rw [hm']; rfl
          have hokShadow : Libc.ExtOk "malloc" [Val.int .u64 (BitVec.ofNat 64 n)] ms os_s (.ptr sa.1 0) sa.2 os_s := by
            rw [hargR]; exact .malloc_ok nr hsz base hba ms sa.2 sa.1 os_s rfl
          refine ⟨.ptr br 0, mr', os_r, .ptr sa.1 0, sa.2, os_s, π.redirect ms.nextBlock mr.nextBlock,
            rfl, hlift hokShadow, by simp [mapVal, hπBs], rfl,
            by change sa.1 < ms.nextBlock + 1; rw [hbs]; exact Nat.lt_succ_self _,
            hagree, Nat.le_succ _, hsim1,
            .inr ⟨rfl, hmrNxt, fun r hlt => hne1 r (Nat.ne_of_lt hlt), hltN1⟩⟩
  · -- `"strcpy"`
    have hex : ∃ rv_s ms' os_s', Strings.StrcpyStep coerced ms os_s rv_s ms' os_s' :=
      Classical.byContradiction fun hne => hPureNoUb (by simpa [pureQueryExt, Strings.StringOutcome] using hne)
    obtain ⟨rv_s, ms', os_s', hokS⟩ := hex
    obtain ⟨bd, bs, od, os_, bytes, rfl, _, _, hcsS, hwS, hdisS, hwrS, hfrS⟩ := strcpyStep_inv hokS
    have hcsR := hsim.cStringBytes_eq hcsS
    have hwR := hsim.writable_of_sim hwS
    have hdisR : π bd ≠ π bs ∨ od.toInt + (bytes.length + 1 : Nat) ≤ os_.toInt ∨
        os_.toInt + (bytes.length + 1 : Nat) ≤ od.toInt := by
      rcases hdisS with hne | h1 | h2
      · exact .inl (fun heq => hne (π.inj heq))
      · exact .inr (.inl h1)
      · exact .inr (.inr h2)
    have hbin : ∀ mb ∈ (bytes ++ [0]).map MemByte.byte, ByteIn (· < ms.nextBlock) mb := by
      intro mb hm; simp only [List.mem_map] at hm; obtain ⟨u, _, rfl⟩ := hm; trivial
    obtain ⟨hgeD, mr1, hwrR, hsim1, hne1, _, hltN1, hnxt1⟩ := hsim.writeBytes hbin hwrS
    have hmapB : ((bytes ++ [0]).map MemByte.byte).map (mapByte π) = (bytes ++ [0]).map MemByte.byte := by
      rw [List.map_map]; apply List.map_congr_left; intro _ _; rfl
    rw [hmapB] at hwrR
    have hfrR : FramePreserved mr mr1 (fun b => b = π bd) :=
      ⟨fun b _ hne => hne1 b hne, fun b _ hnone hsome hne => by rw [hne1 b hne, hnone] at hsome; cases hsome⟩
    have hrealStep := (hStr.strcpy _ _ _ _).mp hReal
    cases out with
    | ub =>
      have hubR : ¬ ∃ ret m' os', Strings.StrcpyStep ([Val.ptr bd od, Val.ptr bs os_].map (mapVal π)) mr os_r ret m' os' := by
        simpa [Strings.StringOutcome] using hrealStep
      exact absurd ⟨.ptr (π bd) od, mr1, os_r, by simpa [mapVal] using Strings.StrcpyStep.copy (π bd) (π bs) od os_ bytes mr mr1 os_r hcsR hwR.2 hdisR hwrR hfrR⟩ hubR
    | ok rv_r mr' os_r' =>
      have hstepR : Strings.StrcpyStep ([Val.ptr bd od, Val.ptr bs os_].map (mapVal π)) mr os_r rv_r mr' os_r' := by
        simpa [Strings.StringOutcome] using hrealStep
      obtain ⟨bdr, bsr, odr, os_r_, bytesr, hargR, rfl, hosEq, hcsR', _, _, hwrR', _⟩ := strcpyStep_inv hstepR
      subst os_r'
      simp only [List.map_cons, List.map_nil, mapVal, List.cons.injEq, Val.ptr.injEq, and_true] at hargR
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hargR
      rw [hcsR, Option.some.injEq] at hcsR'; subst bytesr
      rw [hwrR, Option.some.injEq] at hwrR'; subst mr'
      have hnhD : ¬ hidden (π bd) := fun hh => by
        have hl := writeBytes_live' hwrS; rw [hsim.hidden_none bd hh] at hl; simp at hl
      have hbdIn : bd < ms.nextBlock := hcoIn (.ptr bd od) (by simp)
      have hmsNxt : ms'.nextBlock = ms.nextBlock := writeBytes_nextBlock_eq hwrS
      refine ⟨.ptr (π bd) od, mr1, os_r, .ptr bd od, ms', os_s, π, rfl,
        hlift (by simpa [pureQueryExt, Strings.StringOutcome] using Strings.StrcpyStep.copy bd bs od os_ bytes ms ms' os_s hcsS hwS hdisS hwrS hfrS),
        rfl, rfl, hmsNxt ▸ hbdIn, fun _ _ => rfl, hmsNxt ▸ Nat.le_refl _, hsim1,
        .inl ⟨rfl, hnxt1, fun r hdiff => .inr ⟨bd, Classical.byContradiction (fun hne => hdiff (hne1 r hne)), hgeD, hnhD⟩,
          fun r hlt _ => hltN1 r hlt⟩⟩
  · -- `"strcmp"`
    have hex : ∃ rv_s ms' os_s', Strings.StringStep "strcmp" coerced ms os_s rv_s ms' os_s' :=
      Classical.byContradiction fun hne => hPureNoUb (by simpa [pureQueryExt, Strings.StringOutcome] using hne)
    obtain ⟨rv_s, ms', os_s', hokS⟩ := hex
    obtain ⟨b1, b2, o1, o2, a, b, _, rfl, _, _, _, h1, h2, _⟩ := stringStep_strcmp_inv hokS
    have h1R := hsim.cStringBytes_eq h1
    have h2R := hsim.cStringBytes_eq h2
    have hrealStep := (hStr.strcmp _ _ _ _).mp hReal
    cases out with
    | ub =>
      have hubR : ¬ ∃ ret m' os', Strings.StringStep "strcmp" ([Val.ptr b1 o1, Val.ptr b2 o2].map (mapVal π)) mr os_r ret m' os' := by
        simpa [Strings.StringOutcome] using hrealStep
      exact absurd ⟨_, mr, os_r, by simpa [mapVal] using Strings.StringStep.strcmp (π b1) (π b2) o1 o2 a b mr os_r (Strings.strcmpBytes a b) h1R h2R rfl⟩ hubR
    | ok rv_r mr' os_r' =>
      have hstepR : Strings.StringStep "strcmp" ([Val.ptr b1 o1, Val.ptr b2 o2].map (mapVal π)) mr os_r rv_r mr' os_r' := by
        simpa [Strings.StringOutcome] using hrealStep
      obtain ⟨b1r, b2r, o1r, o2r, ar, br, rr, hargR, rfl, hmrEq, hosEq, h1R', h2R', hsignR⟩ := stringStep_strcmp_inv hstepR
      subst mr' os_r'
      simp only [List.map_cons, List.map_nil, mapVal, List.cons.injEq, Val.ptr.injEq, and_true] at hargR
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hargR
      rw [h1R, Option.some.injEq] at h1R'; subst ar
      rw [h2R, Option.some.injEq] at h2R'; subst br
      exact ⟨_, mr, os_r, .int .i32 rr.toBitVec, ms, os_s, π, rfl,
        hlift (by simpa [pureQueryExt, Strings.StringOutcome] using Strings.StringStep.strcmp b1 b2 o1 o2 a b ms os_s rr h1 h2 hsignR),
        rfl, rfl, trivial, fun _ _ => rfl, Nat.le_refl _, hsim, hnoopEff⟩
  · -- `"strncmp"`
    have hex : ∃ rv_s ms' os_s', Strings.StringStep "strncmp" coerced ms os_s rv_s ms' os_s' :=
      Classical.byContradiction fun hne => hPureNoUb (by simpa [pureQueryExt, Strings.StringOutcome] using hne)
    obtain ⟨rv_s, ms', os_s', hokS⟩ := hex
    obtain ⟨b1, b2, o1, o2, n, expected, _, rfl, _, _, _, hread, _⟩ := stringStep_strncmp_inv hokS
    have hreadR := hsim.strncmpAt_eq 0 n.toNat hread
    have hrealStep := (hStr.strncmp _ _ _ _).mp hReal
    cases out with
    | ub =>
      have hubR : ¬ ∃ ret m' os', Strings.StringStep "strncmp" ([Val.ptr b1 o1, Val.ptr b2 o2, Val.int .u64 n].map (mapVal π)) mr os_r ret m' os' := by
        simpa [Strings.StringOutcome] using hrealStep
      exact absurd ⟨_, mr, os_r, by simpa [mapVal] using Strings.StringStep.strncmp (π b1) (π b2) o1 o2 n expected expected mr os_r hreadR rfl⟩ hubR
    | ok rv_r mr' os_r' =>
      have hstepR : Strings.StringStep "strncmp" ([Val.ptr b1 o1, Val.ptr b2 o2, Val.int .u64 n].map (mapVal π)) mr os_r rv_r mr' os_r' := by
        simpa [Strings.StringOutcome] using hrealStep
      obtain ⟨b1r, b2r, o1r, o2r, nr, expectedr, rr, hargR, rfl, hmrEq, hosEq, hreadR', hsignR⟩ := stringStep_strncmp_inv hstepR
      subst mr' os_r'
      simp only [List.map_cons, List.map_nil, mapVal, List.cons.injEq, Val.ptr.injEq, and_true] at hargR
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hnVal⟩ := hargR
      have hnEq : nr = n := by injection hnVal with _ h2; exact h2.symm
      subst nr
      rw [hreadR, Option.some.injEq] at hreadR'; subst expectedr
      exact ⟨_, mr, os_r, .int .i32 rr.toBitVec, ms, os_s, π, rfl,
        hlift (by simpa [pureQueryExt, Strings.StringOutcome] using Strings.StringStep.strncmp b1 b2 o1 o2 n expected rr ms os_s hread hsignR),
        rfl, rfl, trivial, fun _ _ => rfl, Nat.le_refl _, hsim, hnoopEff⟩

/-! ## 4. Single-Thread Small-Step Backward Simulation (`pool_thread_step_sim`) -/

/-- Effect of one thread small step on shared real memory `mr → mr'`. -/
def PoolStepEffect (N : Nat) (π : BlockPerm) (hidden0 hidden : BlockId → Prop)
    (mr mr' : Mem) : Prop :=
  (mr'.nextBlock = mr.nextBlock ∧
    (∀ r, mr'.blocks r ≠ mr.blocks r → hidden0 r ∨ ∃ b, r = π b ∧ N ≤ b ∧ ¬ hidden (π b)) ∧
    (∀ r, r < N → ¬ hidden0 r → mr'.blocks r = mr.blocks r)) ∨
  (mr.nextBlock ≤ mr'.nextBlock ∧
    (∀ r, r < mr.nextBlock → mr'.blocks r = mr.blocks r) ∧
    (∀ r, r < N → mr'.blocks r = mr.blocks r))

private theorem contBlksVis_agree {hidden : BlockId → Prop} {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {k : Cont}
    (hv : ContBlksVis hidden π1 k) (hi : ContIn P k) : ContBlksVis hidden π2 k := by
  induction k with
  | stop _ => exact trivial
  | stmts _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih => exact ih hv hi
  | blockEnd _ blks _ ih =>
      exact ⟨fun b hm => by rw [← h b (hi.2.1 b hm)]; exact hv.1 b hm, ih hv.2 hi.2.2⟩
  | callFrame _ rb _ _ _ _ _ ih =>
      exact ⟨fun b hm => by rw [← h b (hi.2.1 b hm)]; exact hv.1 b hm, ih hv.2 hi.2.2.2⟩

private theorem contBlksVis_mono_lt {h1 h2 : BlockId → Prop} {π : BlockPerm} {M1 M2 : Nat}
    (hbound : ∀ b, b < M1 → π b < M2)
    (hrev : ∀ r, r < M2 → h2 r → h1 r) {k : Cont}
    (hv : ContBlksVis h1 π k) (hi : ContIn (· < M1) k) : ContBlksVis h2 π k := by
  induction k with
  | stop _ => exact trivial
  | stmts _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih => exact ih hv hi
  | blockEnd _ blks _ ih =>
      exact ⟨fun b hm h2b => hv.1 b hm (hrev (π b) (hbound b (hi.2.1 b hm)) h2b), ih hv.2 hi.2.2⟩
  | callFrame _ rb _ _ _ _ _ ih =>
      exact ⟨fun b hm h2b => hv.1 b hm (hrev (π b) (hbound b (hi.2.1 b hm)) h2b), ih hv.2 hi.2.2.2⟩

private theorem contBlksVis_congr {h1 h2 : BlockId → Prop} {π : BlockPerm}
    (heq : ∀ r, h1 r ↔ h2 r) {k : Cont}
    (hv : ContBlksVis h1 π k) : ContBlksVis h2 π k := by
  induction k with
  | stop _ => exact trivial
  | stmts _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih => exact ih hv
  | blockEnd _ _ _ ih => exact ⟨fun b hm hh => hv.1 b hm ((heq _).mpr hh), ih hv.2⟩
  | callFrame _ _ _ _ _ _ _ ih => exact ⟨fun b hm hh => hv.1 b hm ((heq _).mpr hh), ih hv.2⟩

private theorem envIn_mono {P Q : BlockId → Prop} (h : ∀ b, P b → Q b) {env : Env}
    (he : EnvIn P env) : EnvIn Q env := fun x b t hm => h b (he x b t hm)

private theorem exprFrameIn_mono {P Q : BlockId → Prop} (h : ∀ b, P b → Q b) {f : ExprFrame}
    (hf : ExprFrameIn P f) : ExprFrameIn Q f := by
  cases f with
  | binRhsF _ v _ => cases v with | ptr b _ => exact h b hf | _ => trivial
  | indexIdxF _ p _ => cases p with | ptr b _ => exact h b hf | _ => trivial
  | assignRhsF _ b _ _ => exact h b hf
  | callArgF _ _ done _ =>
    intro v t hm; have hv := hf v t hm; cases v with | ptr b _ => exact h b hv | _ => trivial
  | compInitF _ buf _ _ _ =>
    intro mb hm; have hb := hf mb hm; cases mb with | ptrFrag b _ _ => exact h b hb | _ => trivial
  | _ => trivial

private theorem modSetIn_mono {P Q : BlockId → Prop} (h : ∀ b, P b → Q b) {mods : ModSet}
    (hm : ModSetIn P mods) : ModSetIn Q mods := fun e he => h e.bid (hm e he)

private theorem contIn_mono {P Q : BlockId → Prop} (h : ∀ b, P b → Q b) {k : Cont}
    (hk : ContIn P k) : ContIn Q k := by
  induction k with
  | stop _ => exact trivial
  | stmts _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih => exact ih hk
  | blockEnd _ _ _ ih => exact ⟨envIn_mono h hk.1, fun b hm => h b (hk.2.1 b hm), ih hk.2.2⟩
  | callFrame _ _ _ _ _ _ _ ih =>
      exact ⟨envIn_mono h hk.1, fun b hm => h b (hk.2.1 b hm),
        fun f hm => exprFrameIn_mono h (hk.2.2.1 f hm), ih hk.2.2.2⟩

private theorem mapCont_agree {π1 π2 : BlockPerm} {P : BlockId → Prop}
    (h : ∀ b, P b → π1 b = π2 b) {k : Cont} (hk : ContIn P k) : mapCont π1 k = mapCont π2 k := by
  induction k with
  | stop _ => rfl
  | stmts ss _ ih => exact congrArg (Cont.stmts ss) (ih hk)
  | loop c s b d _ ih => exact congrArg (Cont.loop c s b d) (ih hk)
  | switchCont _ ih => exact congrArg Cont.switchCont (ih hk)
  | blockEnd env blks _ ih =>
      simp only [mapCont, mapEnv_agree h hk.1, mapList_agree h hk.2.1, ih hk.2.2]
  | callFrame env blks rt body fs ctx _ ih =>
      simp only [mapCont, mapEnv_agree h hk.1, mapList_agree h hk.2.1, ih hk.2.2.2,
        List.map_congr_left (fun f hm => mapExprFrame_agree h (hk.2.2.1 f hm))]

private theorem mapEnv_id_of_lt_N {N : Nat} {π : BlockPerm}
    (hfix : ∀ b, b < N → π b = b) {env : Env} (henv : EnvIn (· < N) env) :
    mapEnv π env = env := by
  have h1 : mapEnv π env = mapEnv .id env := mapEnv_agree hfix henv
  rw [h1]; clear h1 henv
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, b, t⟩
    change (x, b, t) :: mapEnv .id tl = (x, b, t) :: tl
    exact congrArg ((x, b, t) :: ·) ih

private theorem step_from_returned_false {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {m : Mem} {os : OSState} {out : RunState}
    (h : Step prog cfg ext (.returned v m os) out) : False := by
  cases h with
  | det hd | readUndefInt hd | strLit hd | localDecl hd | localDecl_ub hd
  | call_internal hd | call_internal_ub hd | call_ext hd | call_ext_ub hd =>
      unfold stepDet at hd; cases hd

private theorem star_step_safe_mono {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s0 s1 : RunState} (hsafe : Safe prog cfg ext s0) (hstar : Star (Step prog cfg ext) s0 s1) :
    Safe prog cfg ext s1 := fun s2 h12 => hsafe s2 (by
  induction h12 with
  | refl => exact hstar
  | tail _ hstep ih => exact .tail ih hstep)

/-- Single-thread backward simulation for any `Sem.Step` under `PoolMemSim`. -/
theorem pool_thread_step_sim {prog : Prog} {N : Nat} {hidden0 hidden : BlockId → Prop}
    {ext : ExtHandler} {ctrl_s ctrl_r : Control} {env : Env} {blks : List BlockId}
    {ms mr : Mem} {os_s os_r : OSState} {k kr : Cont} {π : BlockPerm} {out : RunState}
    (hCore : CoreLibcContracts ext) (hStr : Strings.StringsContracts ext)
    (hGlobalIn : ∀ sym, EnvIn (· < N) ((prog.fnStatics sym) ++ prog.globalEnv))
    (hsub : ∀ r, hidden0 r → hidden r)
    (herrnoHid : hidden0 os_r.errnoBlk)
    (hsim : PoolMemSim N π hidden ms mr)
    (hctrl : ControlRef π ctrl_s ctrl_r)
    (hkRef : ContRef π k kr)
    (hge : ∀ b ∈ blks, N ≤ b) (hvis : ∀ b ∈ blks, ¬ hidden (π b))
    (hkGe : ContBlksGe N k) (hkVis : ContBlksVis hidden π k)
    (hctrlIn : ControlIn (· < ms.nextBlock) ctrl_s)
    (henvIn : EnvIn (· < ms.nextBlock) env)
    (hblksIn : ∀ b ∈ blks, b < ms.nextBlock)
    (hkIn : ContIn (· < ms.nextBlock) k)
    (hSafe : Safe prog strictPointerConfig shadowQueryExt (.running ctrl_s env blks ms os_s k))
    (hStep : Step prog strictPointerConfig ext
      (.running ctrl_r (mapEnv π env) (blks.map π) mr os_r kr) out) :
    (∃ ret_s ms' os_s' ret_r mr' os_r',
      out = .returned ret_r mr' os_r' ∧
      Step prog strictPointerConfig shadowQueryExt
        (.running ctrl_s env blks ms os_s k) (.returned ret_s ms' os_s') ∧
      ret_r = mapVal π ret_s ∧ os_r'.errnoBlk = os_r.errnoBlk ∧
      PoolMemSim N π hidden ms' mr' ∧
      PoolStepEffect N π hidden0 hidden mr mr') ∨
    (∃ ctrl_s' ctrl_r' env' blks' ms' os_s' os_r' k' kr' mr' π',
      out = .running ctrl_r' (mapEnv π' env') (blks'.map π') mr' os_r' kr' ∧
      Step prog strictPointerConfig shadowQueryExt
        (.running ctrl_s env blks ms os_s k) (.running ctrl_s' env' blks' ms' os_s' k') ∧
      os_r'.errnoBlk = os_r.errnoBlk ∧
      ControlRef π' ctrl_s' ctrl_r' ∧
      ContRef π' k' kr' ∧
      (∀ b ∈ blks', N ≤ b) ∧ (∀ b ∈ blks', ¬ hidden (π' b)) ∧
      ContBlksGe N k' ∧ ContBlksVis hidden π' k' ∧
      ControlIn (· < ms'.nextBlock) ctrl_s' ∧ EnvIn (· < ms'.nextBlock) env' ∧
      (∀ b ∈ blks', b < ms'.nextBlock) ∧ ContIn (· < ms'.nextBlock) k' ∧
      PoolMemSim N π' hidden ms' mr' ∧
      PoolStepEffect N π hidden0 hidden mr mr') := by
  have hnoZero : strictPointerConfig.allowAddZeroAny = false := rfl
  have hnoUndef : strictPointerConfig.allowUndefUIntRead = false := rfl
  have hdet_ex : ∃ ds, stepDet prog strictPointerConfig (.running ctrl_s env blks ms os_s k) = some ds := by
    cases hd : stepDet prog strictPointerConfig (.running ctrl_s env blks ms os_s k) with
    | none =>
      exfalso; exact hSafe .ub (.tail (.refl _) (.det_ub hd)) rfl
    | some ds => exact ⟨ds, rfl⟩
  obtain ⟨ds, hdS⟩ := hdet_ex
  have hpost := pool_stepDet_sim (os_r := os_r) hnoZero hnoUndef hsim hctrl hkRef hge hvis hkGe hkVis hctrlIn henvIn hblksIn hkIn hdS
  cases ds with
  | next ss' =>
    cases ss' with
    | ub => exact absurd hpost (by simp [PoolStepDetPost])
    | returned ret_s ms' os_s' =>
      obtain ⟨hosEq, _, _, mr', hdR, hsim', hdiff, _, hltN, hnxt⟩ := hpost
      subst os_s'
      cases hStep with
      | det hd' =>
        rw [hdR, Option.some.injEq] at hd'; cases hd'
        exact .inl ⟨ret_s, ms', os_s, mapVal π ret_s, mr', os_r, rfl, .det hdS, rfl, rfl, hsim',
          .inl ⟨hnxt, fun r hne => .inr (hdiff r hne), fun r hlt _ => hltN r hlt⟩⟩
      | det_ub hd' => rw [hdR] at hd'; cases hd'
      | readUndefInt hd' | strLit hd' | localDecl hd' | localDecl_ub hd'
      | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
        rw [hdR] at hd'; cases hd'
    | running ctrl_s' env' blks' ms' os_s' k' =>
      obtain ⟨hosEq, _, hge', hvis', hkGe', hkVis', hctrlIn', henvIn', hblksIn', hkIn',
        ctrl_r', kr', mr', hdR, hctrl', hkr', hsim', hdiff, _, hltN, hnxt⟩ := hpost
      subst os_s'
      cases hStep with
      | det hd' =>
        rw [hdR, Option.some.injEq] at hd'; cases hd'
        exact .inr ⟨ctrl_s', ctrl_r', env', blks', ms', os_s, os_r, k', kr', mr', π, rfl, .det hdS,
          rfl, hctrl', hkr', hge', hvis', hkGe', hkVis', hctrlIn', henvIn', hblksIn', hkIn', hsim',
          .inl ⟨hnxt, fun r hne => .inr (hdiff r hne), fun r hlt _ => hltN r hlt⟩⟩
      | det_ub hd' => rw [hdR] at hd'; cases hd'
      | readUndefInt hd' | strLit hd' | localDecl hd' | localDecl_ub hd'
      | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
        rw [hdR] at hd'; cases hd'
  | readUndefInt _ _ _ _ _ _ _ _ _ _ =>
    exact absurd hpost (by simp [PoolStepDetPost])
  | allocStr str fs ctx mods env1 blks1 ms1 os1 k1 =>
    obtain ⟨he1, hb1, hm1, ho1, hk1, hfsIn, hmodsIn, fsr, hfsRef, hdR⟩ := hpost
    subst env1 blks1 ms1 os1 k1
    cases hStep with
    | strLit hd' hsz hallocR =>
      rw [hdR, Option.some.injEq] at hd'; cases hd'
      rename_i base m' bid
      let initFn : Nat → MemByte := fun i => .byte ((str.toUTF8[i]?).getD 0)
      let sa := ms.alloc (str.utf8ByteSize + 1) 1 .ro .global base initFn hsz (by decide) (Nat.mod_one _)
      have hinit_map : (fun i => mapByte π (initFn i)) = initFn := by funext i; rfl
      obtain ⟨hbs, hbr, _, hπBs, _, hagree, hsim1, hne1, _, hltN1⟩ :=
        hsim.alloc (init := initFn) (fun _ => trivial) hsz (by decide) (Nat.mod_one _)
          (bs := sa.1) (br := bid) (ms' := sa.2) (mr' := m') rfl (hinit_map ▸ hallocR)
      let π1 := π.redirect ms.nextBlock mr.nextBlock
      change ∀ b, b < ms.nextBlock → π1 b = π b at hagree
      change π1 sa.1 = bid at hπBs
      have hmrNxt : mr.nextBlock ≤ (mr.alloc (str.utf8ByteSize + 1) 1 .ro .global base initFn hsz (by decide) (Nat.mod_one _)).2.nextBlock :=
        Nat.le_succ _
      have hm'_eq : m' = (mr.alloc (str.utf8ByteSize + 1) 1 .ro .global base initFn hsz (by decide) (Nat.mod_one _)).2 :=
        (congrArg Prod.snd hallocR).symm
      have hfsRef1 : FramesRef π1 fs fsr := framesRef_agree (fun b hb => (hagree b hb).symm) hfsRef hfsIn
      have hmods_eq : mapModSet π mods = mapModSet π1 mods := (mapModSet_agree hagree hmodsIn).symm
      have henv_eq : mapEnv π env = mapEnv π1 env := (mapEnv_agree hagree henvIn).symm
      have hblks_eq : blks.map π = blks.map π1 := (mapList_agree hagree hblksIn).symm
      have hkRef1 : ContRef π1 k kr := hkRef.agree (fun b hb => (hagree b hb).symm) hkIn
      have hctrl1 : ControlRef π1
          (.expr (.ret (.rval (.ptr sa.1 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods)
          (.expr (.ret (.rval (.ptr bid 0) (.ptr (.const_ (.int .i8)))) fsr) ctx (mapModSet π mods)) := by
        rw [hmods_eq]
        have hpt : mapVal π1 (.ptr sa.1 0) = .ptr bid 0 := by simp [mapVal, hπBs]
        rw [← hpt]; exact .expr ctx mods (.ret hfsRef1 (.rval (.ptr sa.1 0) _))
      refine .inr ⟨_, _, env, blks, sa.2, os_s, os_r, k, kr, m', π1,
        by rw [henv_eq, hblks_eq], .strLit hdS hsz rfl, rfl, hctrl1, hkRef1, hge,
        fun b hb => by rw [hagree b (hblksIn b hb)]; exact hvis b hb,
        hkGe, contBlksVis_agree (fun b hb => (hagree b hb).symm) hkVis hkIn,
        ⟨⟨by change sa.1 < ms.nextBlock + 1; rw [hbs]; exact Nat.lt_succ_self _,
          fun f hm => exprFrameIn_mono (fun _ h => Nat.lt_succ_of_lt h) (hfsIn f hm)⟩,
         modSetIn_mono (fun _ h => Nat.lt_succ_of_lt h) hmodsIn⟩,
        envIn_mono (fun _ h => Nat.lt_succ_of_lt h) henvIn,
        fun b hb => Nat.lt_succ_of_lt (hblksIn b hb),
        contIn_mono (fun _ h => Nat.lt_succ_of_lt h) hkIn,
        hsim1, .inr ⟨hm'_eq ▸ hmrNxt, fun r hlt => hne1 r (Nat.ne_of_lt hlt), hltN1⟩⟩
    | det hd' | det_ub hd' | readUndefInt hd' | localDecl hd' | localDecl_ub hd'
    | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
      rw [hdR] at hd'; cases hd'
  | allocLocal d init_s? rest env1 blks1 ms1 os1 k1 =>
    obtain ⟨he1, hb1, hm1, ho1, hk1, hinitIn, init_r?, hinitRef, hdR⟩ := hpost
    subst env1 blks1 ms1 os1 k1
    cases hStep with
    | localDecl_ub hd' hbad =>
      rw [hdR, Option.some.injEq] at hd'; cases hd'
      exfalso
      have hex : ∃ base m1 bid m2 hsz hal hba,
          ms.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty)) .rw .stack base
            (fun _ => .undef) hsz hal hba = (bid, m1) ∧
          match init_s? with
          | none => m2 = m1
          | some rv => ∃ r, writePlace prog.tags m1 bid 0 d.ty.stripConst rv = some (r, m2) :=
        Classical.byContradiction fun hne => by
          apply hSafe .ub (.tail (.refl _) (.localDecl_ub hdS (fun base m1 bid m2 hsz hal hba ha hw =>
            hne ⟨base, m1, bid, m2, hsz, hal, hba, ha, hw⟩))) rfl
      obtain ⟨base, ms1, bs, ms2, hsz, hal, hba, haS, hwrS⟩ := hex
      let ra := mr.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty)) .rw .stack base
        (fun _ => .undef) hsz hal hba
      have hinit_eq : (fun _ : Nat => mapByte π MemByte.undef) = (fun _ : Nat => MemByte.undef) := rfl
      obtain ⟨_, _, _, hπBs, _, hagree, hsim1, _⟩ :=
        hsim.alloc (init := fun _ => .undef) (fun _ => trivial) hsz hal hba
          (bs := bs) (br := ra.1) (ms' := ms1) (mr' := ra.2) haS (hinit_eq ▸ rfl)
      cases init_s? with
      | none =>
        cases init_r? with
        | none => exact hbad base ra.2 ra.1 ra.2 hsz hal hba rfl rfl
        | some _ => cases hinitRef
      | some rv_s =>
        cases init_r? with
        | none => cases hinitRef
        | some rv_r =>
          obtain ⟨r_s, hwpS⟩ := hwrS
          have hrvIn : ExprResIn (· < ms.nextBlock) rv_s := hinitIn rv_s rfl
          have hrvIn1 : ExprResIn (· < ms1.nextBlock) rv_s := by
            have hm1Nxt : ms1.nextBlock = ms.nextBlock + 1 := by
              have h1 : ms1 = (ms.alloc _ _ _ _ _ _ _ _ _).2 := (congrArg Prod.snd haS).symm
              rw [h1]; rfl
            rw [hm1Nxt]
            cases rv_s with
            | rval v _ => cases v with | ptr b _ => exact Nat.lt_succ_of_lt hrvIn | _ => trivial
            | lval b _ _ => exact Nat.lt_succ_of_lt hrvIn
            | structVal bs' _ => intro mb hm; have := hrvIn mb hm; cases mb with | ptrFrag b _ _ => exact Nat.lt_succ_of_lt this | _ => trivial
          have href1 : ExprResRef (π.redirect ms.nextBlock mr.nextBlock) rv_s rv_r :=
            hinitRef.agree (fun b hb => (hagree b hb).symm) hrvIn
          obtain ⟨_, r_r, mr2, hwpR, _⟩ := hsim1.writePlace href1 hrvIn1 hwpS
          rw [hπBs] at hwpR
          exact hbad base ra.2 ra.1 mr2 hsz hal hba rfl ⟨r_r, hwpR⟩
    | localDecl hd' hsz hal hba hallocR hwrR =>
      rw [hdR, Option.some.injEq] at hd'; cases hd'
      rename_i base mr1 mr2 bid
      let sa := ms.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty)) .rw .stack base
        (fun _ => .undef) hsz hal hba
      have hinit_eq : (fun _ : Nat => mapByte π MemByte.undef) = (fun _ : Nat => MemByte.undef) := rfl
      obtain ⟨hbs, hbr, hgeBs, hπBs, hnhBr, hagree, hsim1, hne1, _, hltN1⟩ :=
        hsim.alloc (init := fun _ => .undef) (fun _ => trivial) hsz hal hba
          (bs := sa.1) (br := bid) (ms' := sa.2) (mr' := mr1) rfl (hinit_eq ▸ hallocR)
      let π1 := π.redirect ms.nextBlock mr.nextBlock
      change ∀ b, b < ms.nextBlock → π1 b = π b at hagree
      change π1 sa.1 = bid at hπBs
      have hsaNxt : sa.2.nextBlock = ms.nextBlock + 1 := rfl
      have hm1_eq : mr1 = (mr.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty)) .rw .stack base
          (fun _ => .undef) hsz hal hba).2 := (congrArg Prod.snd hallocR).symm
      have hm1Nxt : mr1.nextBlock = mr.nextBlock + 1 := by rw [hm1_eq]; rfl
      have hstep_ms2 : ∃ ms2,
          (match init_s? with
            | none => ms2 = sa.2
            | some rv => ∃ r, writePlace prog.tags sa.2 sa.1 0 d.ty.stripConst rv = some (r, ms2)) ∧
          ms2.nextBlock = sa.2.nextBlock ∧
          PoolMemSim N π1 hidden ms2 mr2 ∧
          PoolStepEffect N π hidden0 hidden mr mr2 := by
        cases init_s? with
        | none =>
          cases init_r? with
          | none =>
            subst hwrR
            exact ⟨sa.2, rfl, rfl, hsim1,
              .inr ⟨by rw [hm1Nxt]; exact Nat.le_succ _, fun r hlt => hne1 r (Nat.ne_of_lt hlt), hltN1⟩⟩
          | some _ => cases hinitRef
        | some rv_s =>
          cases init_r? with
          | none => cases hinitRef
          | some rv_r =>
            obtain ⟨r_r, hwpR⟩ := hwrR
            have hrvIn : ExprResIn (· < ms.nextBlock) rv_s := hinitIn rv_s rfl
            have href1 : ExprResRef π1 rv_s rv_r := hinitRef.agree (fun b hb => (hagree b hb).symm) hrvIn
            have hsb : sa.2.blocks sa.1 = some ⟨max 1 (sizeofTy prog.tags d.ty), max 1 (alignofTy prog.tags d.ty),
                .rw, .stack, base, fun _ => .undef, hsz, hal, hba⟩ := by
              rw [hbs]; exact alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
            have hundef_r : ∀ rblk', mr1.blocks (π1 sa.1) = some rblk' → ∀ i, rblk'.bytes i = .undef := by
              intro rblk' hrblk
              rw [hπBs, hbr, hm1_eq, alloc_blocks_eq, Option.some.injEq] at hrblk
              subst rblk'; intro _; rfl
            have hex0 : ∃ base0 ms0 bs0 ms0' hsz0 hal0 hba0,
                ms.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty)) .rw .stack base0
                  (fun _ => .undef) hsz0 hal0 hba0 = (bs0, ms0) ∧
                ∃ r0, writePlace prog.tags ms0 bs0 0 d.ty.stripConst rv_s = some (r0, ms0') :=
              Classical.byContradiction fun hne => by
                apply hSafe .ub (.tail (.refl _) (.localDecl_ub hdS (fun base0 ms0 bs0 ms0' hsz0 hal0 hba0 ha hw =>
                  hne ⟨base0, ms0, bs0, ms0', hsz0, hal0, hba0, ha, hw⟩))) rfl
            obtain ⟨base0, ms0, bs0, ms0', hsz0, hal0, hba0, ha0, r0, hwp0⟩ := hex0
            have hbs0 : bs0 = sa.1 := ((congrArg Prod.fst ha0).symm).trans hbs.symm
            have hms0_eq : ms0 = (ms.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
                .rw .stack base0 (fun _ => .undef) hsz0 hal0 hba0).2 := (congrArg Prod.snd ha0).symm
            have hm0_agree : ∀ x, x < sa.1 → ms0.blocks x = sa.2.blocks x := fun x hx => by
              have hne : x ≠ ms.nextBlock := Nat.ne_of_lt (hbs ▸ hx)
              rw [hms0_eq, alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne]
              exact (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne).symm
            obtain ⟨r_s, ms2, hwpS, hsim2, hne2, _, hltN2, hnxt2⟩ :=
              hsim1.writePlace_rev_fresh hgeBs hsb hundef_r href1 (hbs ▸ hrvIn)
                (by rw [hbs, hsaNxt]; exact Nat.lt_succ_self _) hm0_agree ⟨r0, ms0', hbs0 ▸ hwp0⟩
                (by rw [hπBs]; exact hwpR)
            have hms2Nxt : ms2.nextBlock = sa.2.nextBlock := by
              obtain ⟨bs', hwb⟩ := C99.Proof.writePlace_writeBytes hwpS
              exact writeBytes_nextBlock_eq hwb
            refine ⟨ms2, ⟨r_s, hwpS⟩, hms2Nxt, hsim2,
              .inr ⟨by rw [hnxt2, hm1Nxt]; exact Nat.le_succ _, fun r hlt => ?_, fun r hlt => (hltN2 r hlt).trans (hltN1 r hlt)⟩⟩
            have hneR : r ≠ π1 sa.1 := by rw [hπBs, hbr]; exact Nat.ne_of_lt hlt
            exact (hne2 r hneR).trans (hne1 r (Nat.ne_of_lt hlt))
      obtain ⟨ms2, hwrS, hms2Nxt, hsim2, heff⟩ := hstep_ms2
      have henv_eq : (d.name, bid, d.ty) :: mapEnv π env = mapEnv π1 ((d.name, sa.1, d.ty) :: env) := by
        change (d.name, bid, d.ty) :: mapEnv π env = (d.name, π1 sa.1, d.ty) :: mapEnv π1 env
        rw [hπBs, mapEnv_agree hagree henvIn]
      have hblks_eq : bid :: blks.map π = (sa.1 :: blks).map π1 := by
        rw [List.map_cons, hπBs, ← mapList_agree hagree hblksIn]
      have hkRef1 : ContRef π1 k kr := hkRef.agree (fun b hb => (hagree b hb).symm) hkIn
      refine .inr ⟨.stmt (.decls rest), .stmt (.decls rest), (d.name, sa.1, d.ty) :: env, sa.1 :: blks,
        ms2, os_s, os_r, k, kr, mr2, π1, by rw [henv_eq, hblks_eq],
        .localDecl hdS hsz hal hba rfl hwrS, rfl, .stmt (.decls rest), hkRef1,
        fun b hb => by rcases List.mem_cons.mp hb with rfl | hb' <;> first | exact hgeBs | exact hge b hb',
        fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hπBs ▸ hnhBr
          · rw [hagree b (hblksIn b hb')]; exact hvis b hb',
        hkGe, contBlksVis_agree (fun b hb => (hagree b hb).symm) hkVis hkIn,
        trivial,
        fun x b t hm => by
          rw [hms2Nxt, hsaNxt]; rcases List.mem_cons.mp hm with h1 | h2
          · cases h1; rw [hbs]; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (henvIn x b t h2),
        fun b hb => by
          rw [hms2Nxt, hsaNxt]; rcases List.mem_cons.mp hb with rfl | hb'
          · rw [hbs]; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hblksIn b hb'),
        contIn_mono (fun _ h => by rw [hms2Nxt, hsaNxt]; exact Nat.lt_succ_of_lt h) hkIn,
        hsim2, heff⟩
    | det hd' | det_ub hd' | readUndefInt hd' | strLit hd'
    | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
      rw [hdR] at hd'; cases hd'
  | callFn sym fnTy argVals fs ctx env1 blks1 ms1 os1 k1 =>
    obtain ⟨he1, hb1, hm1, ho1, hk1, hargsIn, hfsIn, fsr, hfsRef, hdR⟩ := hpost
    subst env1 blks1 ms1 os1 k1
    cases hStep with
    | call_internal_ub hd' hfn hbad =>
      rw [hdR, Option.some.injEq] at hd'; cases hd'
      rename_i fn
      exfalso
      have hex : ∃ coerced_s base callEnv_s callBlks_s ms',
          coerceInternalArgs ms fnTy fn argVals = some coerced_s ∧
          pushCallParams prog.tags ms base 0 (fn.params.zip (coerced_s.take fn.params.length))
            ((prog.fnStatics sym) ++ prog.globalEnv) [] = some (callEnv_s, callBlks_s, ms') :=
        Classical.byContradiction fun hne => by
          apply hSafe .ub (.tail (.refl _) (.call_internal_ub hdS hfn (fun cs b ce cb m' hc hp =>
            hne ⟨cs, b, ce, cb, m', hc, hp⟩))) rfl
      obtain ⟨coerced_s, base, callEnv_s, callBlks_s, ms', hcoS, hpushS⟩ := hex
      obtain ⟨compatible, argsOk⟩ := coerceInternalArgs_eq_some.mp hcoS
      have hcoR := coerceInternalArgs_eq_some.mpr ⟨compatible, hsim.coerceCallArgs argsOk⟩
      have hcoIn := coerceCallArgs_valIn hargsIn argsOk
      have hzipIn : ∀ p v, (p, v) ∈ fn.params.zip (coerced_s.take fn.params.length) → ValIn (· < ms.nextBlock) v := by
        intro p v hm; exact hcoIn v (List.mem_of_mem_take (List.of_mem_zip hm).2)
      have hzipMap : (fn.params.zip (coerced_s.take fn.params.length)).map (fun (p, v) => (p, mapVal π v)) =
          fn.params.zip ((coerced_s.map (mapVal π)).take fn.params.length) := by
        rw [← List.map_take]
        have hzm : ∀ (ps : List Param) (vs : List Val),
            (ps.zip vs).map (fun (p, v) => (p, mapVal π v)) = ps.zip (vs.map (mapVal π)) := by
          intro ps; induction ps with
          | nil => intro _; rfl
          | cons p ps ih => intro vs; cases vs with | nil => rfl | cons v vs => simp [ih]
        exact hzm _ _
      have hglobMap : mapEnv π ((prog.fnStatics sym) ++ prog.globalEnv) = (prog.fnStatics sym) ++ prog.globalEnv :=
        mapEnv_id_of_lt_N hsim.fix_lt_N (hGlobalIn sym)
      have hglobIn : EnvIn (· < ms.nextBlock) ((prog.fnStatics sym) ++ prog.globalEnv) :=
        envIn_mono (fun _ h => Nat.lt_of_lt_of_le h hsim.N_le_next) (hGlobalIn sym)
      obtain ⟨π', mr', hpushR, _⟩ := hsim.pushCallParams_fwd 0 _ _ [] hzipIn hglobIn
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hpushS
      rw [hzipMap, hglobMap] at hpushR
      exact hbad _ base _ _ mr' hcoR hpushR
    | call_internal hd' hfn hcoR hpushR =>
      rw [hdR, Option.some.injEq] at hd'; cases hd'
      rename_i fn _ _ _ base _
      have hexCo : ∃ coerced_s, coerceInternalArgs ms fnTy fn argVals = some coerced_s :=
        Classical.byContradiction fun hne => by
          apply hSafe .ub (.tail (.refl _) (.call_internal_ub hdS hfn (fun cs _ _ _ _ hc _ => hne ⟨cs, hc⟩))) rfl
      obtain ⟨coerced_s, hcoS⟩ := hexCo
      obtain ⟨compatible, argsOk⟩ := coerceInternalArgs_eq_some.mp hcoS
      have hcoR' := coerceInternalArgs_eq_some.mpr ⟨compatible, hsim.coerceCallArgs argsOk⟩
      rw [hcoR', Option.some.injEq] at hcoR; subst hcoR
      have hcoIn := coerceCallArgs_valIn hargsIn argsOk
      have hzipIn : ∀ p v, (p, v) ∈ fn.params.zip (coerced_s.take fn.params.length) → ValIn (· < ms.nextBlock) v := by
        intro p v hm; exact hcoIn v (List.mem_of_mem_take (List.of_mem_zip hm).2)
      have hzipMap : (fn.params.zip (coerced_s.take fn.params.length)).map (fun (p, v) => (p, mapVal π v)) =
          fn.params.zip ((coerced_s.map (mapVal π)).take fn.params.length) := by
        rw [← List.map_take]
        have hzm : ∀ (ps : List Param) (vs : List Val),
            (ps.zip vs).map (fun (p, v) => (p, mapVal π v)) = ps.zip (vs.map (mapVal π)) := by
          intro ps; induction ps with
          | nil => intro _; rfl
          | cons p ps ih => intro vs; cases vs with | nil => rfl | cons v vs => simp [ih]
        exact hzm _ _
      have hglobMap : mapEnv π ((prog.fnStatics sym) ++ prog.globalEnv) = (prog.fnStatics sym) ++ prog.globalEnv :=
        mapEnv_id_of_lt_N hsim.fix_lt_N (hGlobalIn sym)
      have hglobIn : EnvIn (· < ms.nextBlock) ((prog.fnStatics sym) ++ prog.globalEnv) :=
        envIn_mono (fun _ h => Nat.lt_of_lt_of_le h hsim.N_le_next) (hGlobalIn sym)
      rw [← hzipMap, ← hglobMap] at hpushR
      obtain ⟨π', callEnv_s, callBlks_s, ms', hpushS, hceEq, hcbEq, hagree, hmsNxt, hmrNxt,
        hge', hvis', henv', hblks', hsim', hltMr, _, hltN⟩ :=
        hsim.pushCallParams_rev 0 _ _ [] hzipIn hglobIn
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hpushR
      have hfsRef' : FramesRef π' fs fsr := framesRef_agree (fun b hb => (hagree b hb).symm) hfsRef hfsIn
      have hkRef' : ContRef π' k kr := hkRef.agree (fun b hb => (hagree b hb).symm) hkIn
      have hcfRef : ContRef π' (.callFrame env blks fn.retTy fn.body fs ctx k)
          (.callFrame (mapEnv π env) (blks.map π) fn.retTy fn.body fsr ctx kr) := by
        rw [mapEnv_agree (fun b hb => (hagree b hb).symm) henvIn,
          mapList_agree (fun b hb => (hagree b hb).symm) hblksIn]
        exact .callFrame env blks fn.retTy fn.body ctx hfsRef' hkRef'
      refine .inr ⟨.stmt fn.body, .stmt fn.body, callEnv_s, callBlks_s, ms', os_s, os_r,
        .callFrame env blks fn.retTy fn.body fs ctx k, _, _, π',
        by rw [hceEq, hcbEq], .call_internal hdS hfn hcoS hpushS, rfl, .stmt fn.body, hcfRef,
        hge', hvis', ⟨hge, hkGe⟩,
        ⟨fun b hb => by rw [hagree b (hblksIn b hb)]; exact hvis b hb,
         contBlksVis_agree (fun b hb => (hagree b hb).symm) hkVis hkIn⟩,
        trivial, henv', hblks',
        ⟨envIn_mono (fun _ h => Nat.lt_of_lt_of_le h hmsNxt) henvIn,
         fun b hb => Nat.lt_of_lt_of_le (hblksIn b hb) hmsNxt,
         fun f hm => exprFrameIn_mono (fun _ h => Nat.lt_of_lt_of_le h hmsNxt) (hfsIn f hm),
         contIn_mono (fun _ h => Nat.lt_of_lt_of_le h hmsNxt) hkIn⟩,
        hsim', .inr ⟨hmrNxt, hltMr, hltN⟩⟩
    | call_ext_ub hd' hnfn hbad =>
      rw [hdR, Option.some.injEq] at hd'; cases hd'
      exfalso
      have hex : ∃ retTy paramTys variadic coerced_s,
          fnTy.unqual = .fnPtr retTy paramTys variadic ∧
          coerceCallArgs ms paramTys variadic argVals = some coerced_s :=
        Classical.byContradiction fun hne => by
          apply hSafe .ub (.tail (.refl _) (.call_ext_ub hdS hnfn hne)) rfl
      obtain ⟨retTy, paramTys, variadic, coerced_s, hsig, hcoS⟩ := hex
      exact hbad ⟨retTy, paramTys, variadic, coerced_s.map (mapVal π), hsig, hsim.coerceCallArgs hcoS⟩
    | call_ext hd' hnfn hsig hcoR hextR =>
      rw [hdR, Option.some.injEq] at hd'; cases hd'
      rename_i retTy paramTys variadic _ _
      have hexCo : ∃ coerced_s, coerceCallArgs ms paramTys variadic argVals = some coerced_s :=
        Classical.byContradiction fun hne => by
          apply hSafe .ub (.tail (.refl _) (.call_ext_ub hdS hnfn (fun ⟨rt, pts, va, cs, hsig', hco⟩ => by
            rw [hsig] at hsig'; cases hsig'; exact hne ⟨cs, hco⟩))) rfl
      obtain ⟨coerced_s, hcoS⟩ := hexCo
      have hcoR' := hsim.coerceCallArgs hcoS
      rw [hcoR', Option.some.injEq] at hcoR; subst hcoR
      have hcoIn := coerceCallArgs_valIn hargsIn hcoS
      have hShadowNoUb : ¬ shadowQueryExt sym coerced_s ms os_s .ub := fun hub =>
        hSafe .ub (.tail (.refl _) (.call_ext hdS hnfn hsig hcoS hub)) rfl
      obtain ⟨rv_r, mr', os_r', rv_s, ms', os_s', π', rfl, hshOk, hrvEq, hosEq, hrvIn,
        hagree, hmsNxt, hsim', hextEff⟩ :=
        hsim.ext_sim hCore hStr hsub herrnoHid hcoIn hShadowNoUb hextR
      have hfsRef' : FramesRef π' fs fsr := framesRef_agree (fun b hb => (hagree b hb).symm) hfsRef hfsIn
      have henv_eq : mapEnv π env = mapEnv π' env := (mapEnv_agree hagree henvIn).symm
      have hblks_eq : blks.map π = blks.map π' := (mapList_agree hagree hblksIn).symm
      have hkRef' : ContRef π' k kr := hkRef.agree (fun b hb => (hagree b hb).symm) hkIn
      have hctrl' : ControlRef π' (.expr (.ret (.rval rv_s retTy) fs) ctx [])
          (.expr (.ret (.rval rv_r retTy) fsr) ctx []) := by
        rw [hrvEq]; exact .expr ctx [] (.ret hfsRef' (.rval rv_s retTy))
      have heff : PoolStepEffect N π hidden0 hidden mr mr' := by
        rcases hextEff with ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
        · exact .inl ⟨h1, h2, h3⟩
        · exact .inr ⟨by rw [h1]; exact Nat.le_succ _, h2, h3⟩
      refine .inr ⟨_, _, env, blks, ms', os_s', os_r', k, kr, mr', π',
        by rw [henv_eq, hblks_eq], .call_ext hdS hnfn hsig hcoS hshOk,
        hosEq, hctrl', hkRef', hge,
        fun b hb => by rw [hagree b (hblksIn b hb)]; exact hvis b hb,
        hkGe, contBlksVis_agree (fun b hb => (hagree b hb).symm) hkVis hkIn,
        ⟨⟨hrvIn, fun f hm => exprFrameIn_mono (fun _ h => Nat.lt_of_lt_of_le h hmsNxt) (hfsIn f hm)⟩,
         fun _ h => by cases h⟩,
        envIn_mono (fun _ h => Nat.lt_of_lt_of_le h hmsNxt) henvIn,
        fun b hb => Nat.lt_of_lt_of_le (hblksIn b hb) hmsNxt,
        contIn_mono (fun _ h => Nat.lt_of_lt_of_le h hmsNxt) hkIn,
        hsim', heff⟩
    | det hd' | det_ub hd' | readUndefInt hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
      rw [hdR] at hd'; cases hd'

/-! ## 5. Multi-Thread Pool Invariant & Interleaving Simulation (`PoolInv`, `pool_star_sim`) -/

/-- Hidden blocks for thread `i`: the global thread-local cells `hidden0` plus every dynamically
allocated block (`≥ N`) currently owned by any peer `j ≠ i`. -/
def threadHidden {ι : Type} (hidden0 : BlockId → Prop) (owner : BlockId → Option ι)
    (i : ι) (r : BlockId) : Prop :=
  hidden0 r ∨ ∃ j, j ≠ i ∧ owner r = some j

/-- Per-thread shadow coupling between thread `i`'s actual control state in `pool` and a reachable
shadow state starting from `ss0 i` under `shadowQueryExt`. -/
def ThreadShadow {ι : Type} (prog : Prog) (N : Nat) (hidden0 : BlockId → Prop)
    (owner : BlockId → Option ι) (mr : Mem) (i : ι) (tc : ThreadControl)
    (ss0 : RunState) (os0_i : OSState) : Prop :=
  (∃ ret_s ms' os_s' π' ret_r os_r',
    tc = .returned ret_r os_r' ∧
    Star (Step prog strictPointerConfig shadowQueryExt) ss0 (.returned ret_s ms' os_s') ∧
    ret_r = mapVal π' ret_s ∧ os_r'.errnoBlk = os0_i.errnoBlk ∧
    PoolMemSim N π' (threadHidden hidden0 owner i) ms' mr) ∨
  (∃ ctrl_s ctrl_r env blks ms os_s os_r k kr π,
    tc = .running ctrl_r (mapEnv π env) (blks.map π) os_r kr ∧
    Star (Step prog strictPointerConfig shadowQueryExt) ss0 (.running ctrl_s env blks ms os_s k) ∧
    os_r.errnoBlk = os0_i.errnoBlk ∧
    ControlRef π ctrl_s ctrl_r ∧
    ContRef π k kr ∧
    (∀ b ∈ blks, N ≤ b) ∧ (∀ b ∈ blks, ¬ threadHidden hidden0 owner i (π b)) ∧
    ContBlksGe N k ∧ ContBlksVis (threadHidden hidden0 owner i) π k ∧
    ControlIn (· < ms.nextBlock) ctrl_s ∧ EnvIn (· < ms.nextBlock) env ∧
    (∀ b ∈ blks, b < ms.nextBlock) ∧ ContIn (· < ms.nextBlock) k ∧
    PoolMemSim N π (threadHidden hidden0 owner i) ms mr)

/-- Full pool invariant over all finite `ThreadPool.Step` interleavings. -/
def PoolInv {ι : Type} (prog : Prog) (N : Nat) (hidden0 : BlockId → Prop) (mInit : Mem)
    (ss0 : ι → RunState) (os0 : ι → OSState) (pool : ThreadPool ι) : Prop :=
  ∃ owner : BlockId → Option ι,
    N ≤ pool.memory.nextBlock ∧
    (∀ r j, owner r = some j → N ≤ r) ∧
    (∀ r j, owner r = some j → r < pool.memory.nextBlock) ∧
    (∀ r, N ≤ r → r < pool.memory.nextBlock → ∃ j, owner r = some j) ∧
    (∀ r, r < N → ¬ hidden0 r → pool.memory.blocks r = mInit.blocks r) ∧
    (∀ i, ThreadShadow prog N hidden0 owner pool.memory i (pool.threads i) (ss0 i) (os0 i))

private theorem threadShadow_frame_peer {ι : Type} {prog : Prog} {N : Nat}
    {hidden0 : BlockId → Prop} {owner owner' : BlockId → Option ι} {mr mr' : Mem}
    {i : ι} {tc : ThreadControl} {ss0 : RunState} {os0_i : OSState}
    (hts : ThreadShadow prog N hidden0 owner mr i tc ss0 os0_i)
    (hnxt : mr.nextBlock ≤ mr'.nextBlock)
    (hmono : ∀ r, threadHidden hidden0 owner i r → threadHidden hidden0 owner' i r)
    (hnewHid : ∀ r, threadHidden hidden0 owner' i r → threadHidden hidden0 owner i r ∨ mr.nextBlock ≤ r)
    (hhidLt : ∀ r, threadHidden hidden0 owner' i r → r < mr'.nextBlock)
    (hkeep : ∀ r, ¬ threadHidden hidden0 owner' i r → mr'.blocks r = mr.blocks r) :
    ThreadShadow prog N hidden0 owner' mr' i tc ss0 os0_i := by
  have hrevLt : ∀ r, r < mr.nextBlock → threadHidden hidden0 owner' i r → threadHidden hidden0 owner i r := by
    intro r hlt hh'
    cases hnewHid r hh' with
    | inl h0 => exact h0
    | inr hge => exact absurd hlt (Nat.not_lt.mpr hge)
  rcases hts with ⟨ret_s, ms', os_s', π', ret_r, os_r', htc, hstar, hret, hos, hsim⟩ |
    ⟨ctrl_s, ctrl_r, env, blks, ms, os_s, os_r, k, kr, π, htc, hstar, hos, hctrl, hkRef, hge, hvis,
      hkGe, hkVis, hctrlIn, henvIn, hblksIn, hkIn, hsim⟩
  · exact .inl ⟨ret_s, ms', os_s', π', ret_r, os_r', htc, hstar, hret, hos,
      hsim.frame_peer hnxt hmono hnewHid hhidLt hkeep⟩
  · exact .inr ⟨ctrl_s, ctrl_r, env, blks, ms, os_s, os_r, k, kr, π, htc, hstar, hos, hctrl, hkRef, hge,
      fun b hb hh' => hvis b hb (hrevLt (π b) (hsim.lt_next b (hblksIn b hb)) hh'),
      hkGe, contBlksVis_mono_lt (fun b hb => hsim.lt_next b hb) hrevLt hkVis hkIn,
      hctrlIn, henvIn, hblksIn, hkIn,
      hsim.frame_peer hnxt hmono hnewHid hhidLt hkeep⟩

/-- Every single `ThreadPool.Step` preserves `PoolInv`. -/
theorem pool_step_preserves_inv {ι : Type} [DecidableEq ι] {prog : Prog} {N : Nat}
    {hidden0 : BlockId → Prop} {mInit : Mem} {ext : ExtHandler}
    {ss0 : ι → RunState} {os0 : ι → OSState} {pool pool' : ThreadPool ι}
    (hCore : CoreLibcContracts ext) (hStr : Strings.StringsContracts ext)
    (hGlobalIn : ∀ sym, EnvIn (· < N) ((prog.fnStatics sym) ++ prog.globalEnv))
    (hhid0Lt : ∀ r, hidden0 r → r < N)
    (herrnoHid : ∀ i, hidden0 (os0 i).errnoBlk)
    (hSafeAll : ∀ i, Safe prog strictPointerConfig shadowQueryExt (ss0 i))
    (hInv : PoolInv prog N hidden0 mInit ss0 os0 pool)
    (hStep : ThreadPool.Step prog strictPointerConfig ext pool pool') :
    PoolInv prog N hidden0 mInit ss0 os0 pool' := by
  cases hStep with
  | run i out hstep =>
    obtain ⟨owner, hNle, hownGe, hownLt, hgeOwned, hpresInit, hTS⟩ := hInv
    have hti := hTS i
    rcases hti with ⟨ret_s, ms', os_s', π', ret_r, os_r', htc, _, _, _, _⟩ |
      ⟨ctrl_s, ctrl_r, env, blks, ms, os_s, os_r, k, kr, π, htc, hstar_i, hos_i, hctrl, hkRef, hge, hvis,
        hkGe, hkVis, hctrlIn, henvIn, hblksIn, hkIn, hsim_i⟩
    · rw [htc] at hstep; exact False.elim (step_from_returned_false hstep)
    · rw [htc] at hstep
      have hSafe_i := star_step_safe_mono (hSafeAll i) hstar_i
      have hres := pool_thread_step_sim hCore hStr hGlobalIn
        (fun r h => .inl h) (hos_i ▸ herrnoHid i) hsim_i hctrl hkRef hge hvis hkGe hkVis
        hctrlIn henvIn hblksIn hkIn hSafe_i hstep
      -- Unify the `mr'` and effect from both branches (returned vs running)
      have hstep_post : ∀ {mr' : Mem} (heff : PoolStepEffect N π hidden0 (threadHidden hidden0 owner i) pool.memory mr')
          (hupd : ∀ owner' : BlockId → Option ι,
            (∀ r, threadHidden hidden0 owner' i r ↔ threadHidden hidden0 owner i r) →
            ThreadShadow prog N hidden0 owner' mr' i (.suspend out) (ss0 i) (os0 i)),
          mr' = threadMemory out pool.memory →
          PoolInv prog N hidden0 mInit ss0 os0 (pool.afterStep i out) := by
        intro mr' heff hupd hmrEq
        unfold PoolInv ThreadPool.afterStep; dsimp only
        rw [← hmrEq]
        rcases heff with ⟨hnxt, hdiff, hltN⟩ | ⟨hnxt, hltMr, hltN⟩
        · -- Non-allocating step: `owner` stays identical
          refine ⟨owner, hnxt ▸ hNle, hownGe, fun r j h => hnxt ▸ hownLt r j h,
            fun r h1 h2 => hgeOwned r h1 (hnxt ▸ h2),
            fun r hr hnh0 => (hltN r hr hnh0).trans (hpresInit r hr hnh0),
            fun k => ?_⟩
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte]; exact hupd owner (fun _ => Iff.rfl)
          · simp only [hki, ↓reduceIte]
            refine threadShadow_frame_peer (hTS k) (hnxt ▸ Nat.le_refl _) (fun _ h => h)
              (fun _ h => .inl h) (fun r hr => ?_) (fun r hnhk => ?_)
            · rw [hnxt]
              rcases hr with h0 | ⟨j, _, hj⟩
              · exact Nat.lt_of_lt_of_le (hhid0Lt r h0) hNle
              · exact hownLt r j hj
            · exact Classical.byContradiction fun hne => by
                rcases hdiff r hne with h0 | ⟨b, rfl, hgeB, hnhI⟩
                · exact hnhk (.inl h0)
                · have hrGeN : N ≤ π b := hsim_i.ge_N_of_ge_N hgeB
                  have hrLt : π b < pool.memory.nextBlock := Classical.byContradiction fun hgeM => by
                    have h1 := pool.memory.fresh (π b) (Nat.le_of_not_lt hgeM)
                    have h2 := mr'.fresh (π b) (hnxt ▸ Nat.le_of_not_lt hgeM)
                    exact hne (h2.trans h1.symm)
                  obtain ⟨j, hj⟩ := hgeOwned (π b) hrGeN hrLt
                  have hji : j = i := Classical.byContradiction fun hneJ => hnhI (.inr ⟨j, hneJ, hj⟩)
                  subst j
                  exact hnhk (.inr ⟨i, Ne.symm hki, hj⟩)
        · -- Allocating step: assign `[pool.memory.nextBlock, mr'.nextBlock)` to thread `i`
          let owner' : BlockId → Option ι := fun r =>
            if pool.memory.nextBlock ≤ r ∧ r < mr'.nextBlock then some i else owner r
          have hownEqI : ∀ r, threadHidden hidden0 owner' i r ↔ threadHidden hidden0 owner i r := by
            intro r; constructor
            · rintro (h0 | ⟨j, hji, hj⟩)
              · exact .inl h0
              · dsimp only [owner'] at hj
                split at hj
                · cases hj; exact absurd rfl hji
                · exact .inr ⟨j, hji, hj⟩
            · rintro (h0 | ⟨j, hji, hj⟩)
              · exact .inl h0
              · have hlt : r < pool.memory.nextBlock := hownLt r j hj
                refine .inr ⟨j, hji, ?_⟩
                dsimp only [owner']; simp [Nat.not_le.mpr hlt, hj]
          refine ⟨owner', Nat.le_trans hNle hnxt, ?_, ?_, ?_, ?_, fun k => ?_⟩
          · intro r j hj; dsimp only [owner'] at hj
            split at hj
            · next h => exact Nat.le_trans hNle h.1
            · exact hownGe r j hj
          · intro r j hj; dsimp only [owner'] at hj
            split at hj
            · next h => exact h.2
            · exact Nat.lt_of_lt_of_le (hownLt r j hj) hnxt
          · intro r h1 h2
            by_cases hlt : r < pool.memory.nextBlock
            · obtain ⟨j, hj⟩ := hgeOwned r h1 hlt
              exact ⟨j, by dsimp only [owner']; simp [Nat.not_le.mpr hlt, hj]⟩
            · exact ⟨i, by dsimp only [owner']; simp [Nat.le_of_not_lt hlt, h2]⟩
          · intro r hr hnh0; exact (hltN r hr).trans (hpresInit r hr hnh0)
          · by_cases hki : k = i
            · subst hki; simp only [↓reduceIte]; exact hupd owner' hownEqI
            · simp only [hki, ↓reduceIte]
              refine threadShadow_frame_peer (hTS k) hnxt ?_ ?_ ?_ ?_
              · rintro r (h0 | ⟨j, hjk, hj⟩)
                · exact .inl h0
                · have hlt := hownLt r j hj
                  exact .inr ⟨j, hjk, by dsimp only [owner']; simp [Nat.not_le.mpr hlt, hj]⟩
              · rintro r (h0 | ⟨j, hjk, hj⟩)
                · exact .inl (.inl h0)
                · dsimp only [owner'] at hj
                  split at hj
                  · next h => exact .inr h.1
                  · exact .inl (.inr ⟨j, hjk, hj⟩)
              · rintro r (h0 | ⟨j, _, hj⟩)
                · exact Nat.lt_of_lt_of_le (hhid0Lt r h0) (Nat.le_trans hNle hnxt)
                · dsimp only [owner'] at hj
                  split at hj
                  · next h => exact h.2
                  · exact Nat.lt_of_lt_of_le (hownLt r j hj) hnxt
              · intro r hnhk
                by_cases hlt : r < pool.memory.nextBlock
                · exact hltMr r hlt
                · by_cases hlt' : r < mr'.nextBlock
                  · exfalso
                    exact hnhk (.inr ⟨i, Ne.symm hki, by dsimp only [owner']; simp [Nat.le_of_not_lt hlt, hlt']⟩)
                  · rw [mr'.fresh r (Nat.le_of_not_lt hlt'), pool.memory.fresh r (Nat.le_of_not_lt hlt)]
      rcases hres with ⟨ret_s, ms', os_s', ret_r, mr', os_r', rfl, hshStep, hretEq, hosEq, hsim', heff⟩ |
        ⟨ctrl_s', ctrl_r', env', blks', ms', os_s', os_r', k', kr', mr', π', rfl, hshStep, hosEq,
          hctrl', hkr', hge', hvis', hkGe', hkVis', hctrlIn', henvIn', hblksIn', hkIn', hsim', heff⟩
      · refine hstep_post heff (fun owner' heqI => .inl ⟨ret_s, ms', os_s', π, ret_r, os_r', rfl,
          .tail hstar_i hshStep, hretEq, hosEq.trans hos_i,
          hsim'.congr_hidden (fun r => (heqI r).symm)⟩) rfl
      · refine hstep_post heff (fun owner' heqI => .inr ⟨ctrl_s', ctrl_r', env', blks', ms', os_s', os_r', k', kr', π',
          rfl, .tail hstar_i hshStep, hosEq.trans hos_i, hctrl', hkr', hge',
          fun b hb hh => hvis' b hb ((heqI _).mp hh),
          hkGe', contBlksVis_congr (fun r => (heqI r).symm) hkVis',
          hctrlIn', henvIn', hblksIn', hkIn',
          hsim'.congr_hidden (fun r => (heqI r).symm)⟩) rfl

/-! ## 6. Initialization (`pool_init_inv`) & Multi-Step Simulation (`pool_star_sim`) -/

private theorem controlRef_id_callState_ctrl {prog : Prog} {gEnv : Env} {m : Mem} {os : OSState}
    {fnName : String} {args : List Val} {s : RunState}
    (hcs : callState prog gEnv m os fnName args = some s)
    (hargsIn : ∀ a ∈ args, ValIn (· < m.nextBlock) a) :
    ∃ ctrl retTy,
      s = .running ctrl gEnv [] m os (.stop retTy) ∧
      (∀ m' os', callState prog gEnv m' os' fnName args =
        some (.running ctrl gEnv [] m' os' (.stop retTy))) ∧
      ControlRef .id ctrl ctrl ∧
      ControlIn (· < m.nextBlock) ctrl := by
  unfold callState at hcs
  cases hpr : prog.fnProtos fnName with
  | none => rw [hpr] at hcs; cases hcs
  | some sig =>
    rcases sig with ⟨retTy, paramTys, variadic⟩
    rw [hpr] at hcs; simp only [bind, Option.bind, pure, Pure.pure] at hcs
    cases hrev : args.reverse with
    | nil =>
      rw [hrev] at hcs; cases hcs
      refine ⟨_, retTy, rfl, fun m' os' => by unfold callState; simp [hpr, hrev], ?_, ?_⟩
      · have h1 : mapModSet .id [] = [] := rfl
        have h2 : ([ExprFrame.callFnF []]).map (mapExprFrame .id) = [.callFnF []] := rfl
        rw [← h1, ← h2]
        exact .expr .returnVal [] (.ret (framesRef_map .id [.callFnF []]) (.rval (.fnPtr fnName) (.fnPtr retTy paramTys variadic)))
      · refine ⟨⟨trivial, fun f hm => ?_⟩, fun _ h => by cases h⟩
        simp only [List.mem_singleton] at hm; subst hm; trivial
    | cons last revInit =>
      rw [hrev] at hcs; cases hcs
      have hlastMem : last ∈ args := by
        have : last ∈ args.reverse := by rw [hrev]; simp
        exact List.mem_reverse.mp this
      have hinitMem : ∀ a ∈ revInit.reverse, a ∈ args := fun a ha => by
        have : a ∈ args.reverse := by rw [hrev]; exact List.mem_cons_of_mem _ (List.mem_reverse.mp ha)
        exact List.mem_reverse.mp this
      refine ⟨_, retTy, rfl, fun m' os' => by unfold callState; simp [hpr, hrev], ?_, ?_⟩
      · have hdone_id : (revInit.reverse.map (·, CTy.void)).map (fun (v, t) => (mapVal .id v, t)) =
            revInit.reverse.map (·, CTy.void) := by
          rw [List.map_map]; apply List.map_congr_left; intro v _; simp [mapVal_id]
        have href0 : ControlRef .id
            (.expr (.ret (.rval last .void) [.callArgF fnName (.fnPtr retTy paramTys variadic) (revInit.reverse.map (·, .void)) []]) .returnVal [])
            (.expr (.ret (.rval (mapVal .id last) .void) ([.callArgF fnName (.fnPtr retTy paramTys variadic) (revInit.reverse.map (·, .void)) []].map (mapExprFrame .id))) .returnVal (mapModSet .id [])) :=
          .expr .returnVal [] (.ret (framesRef_map .id _) (.rval last .void))
        rw [mapVal_id] at href0
        simp only [mapModSet, List.map_cons, List.map_nil, mapExprFrame, hdone_id] at href0
        exact href0
      · refine ⟨⟨hargsIn last hlastMem, fun f hm => ?_⟩, fun _ h => by cases h⟩
        simp only [List.mem_singleton] at hm; subst hm
        intro v t hmem
        simp only [List.mem_map, Prod.mk.injEq] at hmem
        obtain ⟨a, ha, rfl, _⟩ := hmem
        exact hargsIn a (hinitMem a ha)

/-- Establishes `PoolInv` at the start of concurrent reader execution from `freezeCleanMem`. -/
theorem pool_init_inv {ι : Type} {prog : Prog} {gEnv : Env} {m : Mem}
    {hidden0 : BlockId → Prop} {os : ι → OSState} {fnNames : ι → String}
    {argss : ι → List Val} {start : ThreadPool ι}
    (hhid0Lt : ∀ r, hidden0 r → r < m.nextBlock)
    (hMem : start.memory = m)
    (hEnvIn : EnvIn (· < m.nextBlock) gEnv)
    (hArgsIn : ∀ i, ∀ a ∈ argss i, ValIn (· < m.nextBlock) a)
    (hStart : ∀ i, callState prog gEnv m (os i) (fnNames i) (argss i) =
      some ((start.threads i).resume start.memory)) :
    ∃ ss0 : ι → RunState,
      (∀ i, callState prog gEnv (freezeCleanMem m.nextBlock hidden0 m) (os i) (fnNames i) (argss i) =
        some (ss0 i)) ∧
      PoolInv prog m.nextBlock hidden0 m ss0 os start := by
  have hEx : ∀ i, ∃ ctrl retTy,
      start.threads i = .running ctrl gEnv [] (os i) (.stop retTy) ∧
      callState prog gEnv (freezeCleanMem m.nextBlock hidden0 m) (os i) (fnNames i) (argss i) =
        some (.running ctrl gEnv [] (freezeCleanMem m.nextBlock hidden0 m) (os i) (.stop retTy)) ∧
      ControlRef .id ctrl ctrl ∧
      ControlIn (· < m.nextBlock) ctrl := by
    intro i
    obtain ⟨ctrl, retTy, hsEq, hcsAll, href, hin⟩ := controlRef_id_callState_ctrl (hStart i) (hArgsIn i)
    cases hti : start.threads i with
    | returned _ _ => rw [hti] at hsEq; simp [ThreadControl.resume] at hsEq
    | ub => rw [hti] at hsEq; simp [ThreadControl.resume] at hsEq
    | running c e b o k =>
      rw [hti] at hsEq; simp only [ThreadControl.resume, RunState.running.injEq] at hsEq
      obtain ⟨rfl, rfl, rfl, _, rfl, rfl⟩ := hsEq
      exact ⟨c, retTy, rfl, hcsAll _ _, href, hin⟩
  classical
  let ss0 : ι → RunState := fun i =>
    .running (hEx i).choose gEnv [] (freezeCleanMem m.nextBlock hidden0 m) (os i) (.stop (hEx i).choose_spec.choose)
  refine ⟨ss0, fun i => (hEx i).choose_spec.choose_spec.2.1,
    fun _ => none, hMem ▸ Nat.le_refl _, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ h1 h2 => by rw [hMem] at h2; omega), (fun _ _ _ => by rw [hMem]), fun i => ?_⟩
  have hspec := (hEx i).choose_spec.choose_spec
  have hsim0 : PoolMemSim m.nextBlock .id (threadHidden hidden0 (fun _ => none) i)
      (freezeCleanMem m.nextBlock hidden0 m) start.memory := by
    rw [hMem]
    exact (poolMemSim_init hhid0Lt).congr_hidden (fun r => by simp [threadHidden])
  have hmapEnv : mapEnv .id gEnv = gEnv := mapEnv_id_of_lt_N (fun _ _ => rfl) hEnvIn
  refine .inr ⟨(hEx i).choose, (hEx i).choose, gEnv, [], freezeCleanMem m.nextBlock hidden0 m,
    os i, os i, .stop (hEx i).choose_spec.choose, .stop (hEx i).choose_spec.choose, .id, ?_, .refl _, rfl,
    hspec.2.2.1, .stop _, (fun _ h => by cases h), (fun _ h => by cases h), trivial, trivial,
    hspec.2.2.2, hEnvIn, (fun _ h => by cases h), trivial, hsim0⟩
  rw [hmapEnv]; exact hspec.1

/-- Full multi-step concurrent reader pool simulation over arbitrary finite interleavings
`Star (ThreadPool.Step prog strictPointerConfig ext) start finish`. -/
theorem pool_star_sim {ι : Type} [DecidableEq ι] {prog : Prog} {gEnv : Env} {m : Mem}
    {hidden0 : BlockId → Prop} {ext : ExtHandler} {os : ι → OSState}
    {fnNames : ι → String} {argss : ι → List Val} {start finish : ThreadPool ι}
    (hCore : CoreLibcContracts ext) (hStr : Strings.StringsContracts ext)
    (hGlobalIn : ∀ sym, EnvIn (· < m.nextBlock) ((prog.fnStatics sym) ++ prog.globalEnv))
    (hhid0Lt : ∀ r, hidden0 r → r < m.nextBlock)
    (herrnoHid : ∀ i, hidden0 (os i).errnoBlk)
    (hMem : start.memory = m)
    (hEnvIn : EnvIn (· < m.nextBlock) gEnv)
    (hArgsIn : ∀ i, ∀ a ∈ argss i, ValIn (· < m.nextBlock) a)
    (hStart : ∀ i, callState prog gEnv m (os i) (fnNames i) (argss i) =
      some ((start.threads i).resume start.memory))
    (hSafeSolo : ∀ i ss,
      callState prog gEnv (freezeCleanMem m.nextBlock hidden0 m) (os i) (fnNames i) (argss i) = some ss →
      Safe prog strictPointerConfig shadowQueryExt ss)
    (hStar : Star (ThreadPool.Step prog strictPointerConfig ext) start finish) :
    (∀ i, finish.threads i ≠ .ub) ∧
    (∀ r, r < m.nextBlock → ¬ hidden0 r → finish.memory.blocks r = m.blocks r) ∧
    (∀ i ret_r os_r', finish.threads i = .returned ret_r os_r' →
      ∃ ss ret_s ms' os_s' π' hidden_i,
        callState prog gEnv (freezeCleanMem m.nextBlock hidden0 m) (os i) (fnNames i) (argss i) = some ss ∧
        Star (Step prog strictPointerConfig shadowQueryExt) ss (.returned ret_s ms' os_s') ∧
        ret_r = mapVal π' ret_s ∧
        os_r'.errnoBlk = (os i).errnoBlk ∧
        PoolMemSim m.nextBlock π' hidden_i ms' finish.memory) := by
  obtain ⟨ss0, hss0, hInv0⟩ := pool_init_inv hhid0Lt hMem hEnvIn hArgsIn hStart
  have hSafeAll : ∀ i, Safe prog strictPointerConfig shadowQueryExt (ss0 i) :=
    fun i => hSafeSolo i (ss0 i) (hss0 i)
  have hInvF : PoolInv prog m.nextBlock hidden0 m ss0 os finish := by
    induction hStar with
    | refl => exact hInv0
    | tail _ hstep ih =>
      exact pool_step_preserves_inv hCore hStr hGlobalIn hhid0Lt herrnoHid hSafeAll ih hstep
  obtain ⟨owner, _, _, _, _, hpres, hTS⟩ := hInvF
  refine ⟨fun i hub => ?_, hpres, fun i ret_r os_r' hret => ?_⟩
  · rcases hTS i with ⟨_, _, _, _, _, _, htc, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, htc, _⟩ <;>
      rw [hub] at htc <;> cases htc
  · rcases hTS i with ⟨ret_s, ms', os_s', π', ret_r', os_r'', htc, hstar_i, hretEq, hosEq, hsim_i⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, htc, _⟩
    · rw [hret] at htc; cases htc
      exact ⟨ss0 i, ret_s, ms', os_s', π', threadHidden hidden0 owner i, hss0 i, hstar_i, hretEq, hosEq, hsim_i⟩
    · rw [hret] at htc; cases htc

end Libpsl.Proof.Concurrency
