import SepLogic.Flow

/-!
# NUL-Terminated Strings (`SepLogic.CStr`)

A C string that a function only reads lives in the caller's frame, like any other
read-only buffer (`SepLogic.Bytes`). `CStr tags F b el o n` says that block `b` of the
frame holds a string that starts at byte offset `o` and has length `n`: the `n` bytes
from `o` are non-zero, the byte at `o + n` is zero, and the block is a readable buffer
of elements of type `el` up to and including the terminator. Every pointer rule of
`SepLogic.Bytes` applies to it through `CStr.farr`.

`FStr F b o n` is the part of it that does not mention C types (the bytes themselves);
it is what the specs of the libc string functions require.

The file has three parts: the predicate and its lemmas, rules for reading a byte of a
string that also say whether it is the terminator, and specs for `strlen` (proven
against the trusted libc model) and `strchr` (which the model does not have: its spec
is a hypothesis of whoever calls it).
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-! ## The predicate -/

/-- From byte `o` of the block: `n` non-zero bytes, then a zero byte, all inside it. -/
def StrBlk (blk : Block) (o n : Nat) : Prop :=
  o + n < blk.size ∧
  (∀ i, i < n → ∃ x : UInt8, blk.bytes (o + i) = .byte x ∧ x ≠ 0) ∧
  blk.bytes (o + n) = .byte 0

/-- Block `b` of the frame holds a NUL-terminated string of length `n` at offset `o`. -/
def FStr (F : PMem) (b : BlockId) (o : Int) (n : Nat) : Prop :=
  0 ≤ o ∧ ∃ blk, F b = some blk ∧ StrBlk blk o.toNat n

/-- Block `b` of the frame is a readable buffer of elements of type `el` that holds a
NUL-terminated string of length `n` at offset `o`. -/
def CStr (tags : TypeEnv) (F : PMem) (b : BlockId) (el : CTy) (o : Int) (n : Nat) : Prop :=
  FArr tags F b el (o.toNat + n + 1) ∧ FStr F b o n

theorem StrBlk.tail {blk : Block} {o n o' n' : Nat} (h : StrBlk blk o n)
    (h1 : o ≤ o') (h2 : o' + n' = o + n) : StrBlk blk o' n' := by
  obtain ⟨hsz, hnz, hz⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    have := hnz (o' - o + i) (by omega)
    rwa [show o + (o' - o + i) = o' + i by omega] at this
  · rwa [h2]

theorem FStr.nonneg {F : PMem} {b : BlockId} {o : Int} {n : Nat} (h : FStr F b o n) : 0 ≤ o := h.1

/-- A string lies inside an object, so its end is below `PTRDIFF_MAX`. -/
theorem FStr.bound {F : PMem} {b : BlockId} {o : Int} {n : Nat} (h : FStr F b o n) :
    o + n < 9223372036854775808 := by
  obtain ⟨h0, blk, _, hs⟩ := h
  have h1 := hs.1
  have h2 := blk.sizeLt
  rw [ptrDiffLimit_val] at h2
  omega

theorem FStr.mono {F F' : PMem} {b : BlockId} {o : Int} {n : Nat}
    (h : FStr F b o n) (hsub : PMem.Sub F F') : FStr F' b o n := by
  obtain ⟨h0, blk, hF, hs⟩ := h
  exact ⟨h0, blk, hsub b blk hF, hs⟩

/-- A suffix of a string is a string: `o'` lies between the start and the terminator. -/
theorem FStr.tail {F : PMem} {b : BlockId} {o o' : Int} {n n' : Nat}
    (h : FStr F b o n) (h1 : o ≤ o') (h2 : o' + n' = o + n) : FStr F b o' n' := by
  obtain ⟨h0, blk, hF, hs⟩ := h
  exact ⟨by omega, blk, hF, hs.tail (by omega) (by omega)⟩

theorem CStr.fstr {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {o : Int} {n : Nat}
    (h : CStr tags F b el o n) : FStr F b o n := h.2

theorem CStr.nonneg {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {o : Int} {n : Nat}
    (h : CStr tags F b el o n) : 0 ≤ o := h.2.1

/-- The buffer the string lies in, with its length as a number `L` the arithmetic side
conditions of the pointer rules can use: `L = o + n + 1`. -/
theorem CStr.farr {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {o : Int} {n : Nat}
    (h : CStr tags F b el o n) : ∃ L : Nat, (L : Int) = o + n + 1 ∧ FArr tags F b el L :=
  ⟨o.toNat + n + 1, by have := h.nonneg; omega, h.1⟩

theorem CStr.mono {tags : TypeEnv} {F F' : PMem} {b : BlockId} {el : CTy} {o : Int} {n : Nat}
    (h : CStr tags F b el o n) (hsub : PMem.Sub F F') : CStr tags F' b el o n :=
  ⟨h.1.mono hsub, h.2.mono hsub⟩

/-- A suffix of a string is a string, in the same buffer. -/
theorem CStr.tail {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {o o' : Int} {n n' : Nat}
    (h : CStr tags F b el o n) (h1 : o ≤ o') (h2 : o' + n' = o + n) : CStr tags F b el o' n' := by
  have h0 := h.nonneg
  have hlen : o'.toNat + n' + 1 = o.toNat + n + 1 := by omega
  exact ⟨hlen ▸ h.1, h.2.tail h1 h2⟩

/-! ## What the libc model computes on a string -/

theorem strlenAt_go {blk : Block} {o n : Nat} (h : StrBlk blk o n) :
    ∀ (d i : Nat), i + d = n → Mem.strlenAt.go blk o (o + i) = some n := by
  obtain ⟨hsz, hnz, hz⟩ := h
  intro d
  induction d with
  | zero =>
    intro i hi
    have hi' : i = n := by omega
    subst hi'
    rw [Mem.strlenAt.go]
    simp only [hsz, ↓reduceDIte, hz]
    simp
  | succ d ih =>
    intro i hi
    obtain ⟨x, hx, hx0⟩ := hnz i (by omega)
    rw [Mem.strlenAt.go]
    have hlt : o + i < blk.size := by omega
    simp only [hlt, ↓reduceDIte, hx]
    rw [show o + i + 1 = o + (i + 1) by omega]
    exact ih (i + 1) (by omega)

/-- `strlen` of the model on a string of the frame. -/
theorem strlenAt_of_block {m : Mem} {b : BlockId} {blk : Block} {o : Int} {n : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ o) (hs : StrBlk blk o.toNat n) :
    m.strlenAt b (Int64.ofInt o) = some n := by
  have hto : (Int64.ofInt o).toInt = o :=
    ofInt_off_toInt (n := blk.size) h0 (by have := hs.1; omega) blk.sizeLt
  have hle : o ≤ (blk.size : Int) := by have := hs.1; omega
  have hgo := strlenAt_go hs n 0 (by omega)
  simp only [Nat.add_zero] at hgo
  simp [Mem.strlenAt, hb, hto, h0, hle, hgo]

/-! ## Reading a byte of a string -/

/-- The byte at offset `q` of a string: concrete, and zero exactly at the terminator. -/
theorem StrBlk.byte_at {blk : Block} {o n : Nat} (h : StrBlk blk o n) {q : Nat}
    (h0 : o ≤ q) (h1 : q ≤ o + n) : ∃ u : UInt8, blk.bytes q = .byte u ∧ (u = 0 ↔ q = o + n) := by
  obtain ⟨_, hnz, hz⟩ := h
  by_cases hq : q = o + n
  · subst hq
    exact ⟨0, hz, by simp⟩
  · obtain ⟨u, hu, hu0⟩ := hnz (q - o) (by omega)
    rw [show o + (q - o) = q by omega] at hu
    exact ⟨u, hu, by simp [hu0, hq]⟩

/-- How the predicate is established: a block of the frame whose bytes are concrete up
to a zero byte holds a string, readable at any one-byte integer type. -/
theorem CStr.of_block {tags : TypeEnv} {F : PMem} {b : BlockId} {blk : Block} {el : CTy}
    {k : IntKind} {o : Int} {n : Nat} (hF : F b = some blk) (hby : ByteTy el k) (h0 : 0 ≤ o)
    (hs : StrBlk blk o.toNat n) (hpre : ∀ i, i < o.toNat → ∃ u : UInt8, blk.bytes i = .byte u) :
    CStr tags F b el o n := by
  refine ⟨⟨blk, hF, ?_, ?_⟩, h0, blk, hF, hs⟩
  · rw [hby.sizeof]; have := hs.1; omega
  · intro i hi m b' hb'
    rw [hby.sizeof]
    have hbyte : ∃ u : UInt8, blk.bytes i = .byte u := by
      by_cases hio : i < o.toNat
      · exact hpre i hio
      · obtain ⟨u, hu, _⟩ := hs.byte_at (q := i) (by omega) (by omega)
        exact ⟨u, hu⟩
    obtain ⟨u, hu⟩ := hbyte
    obtain ⟨x, hrd, _⟩ := readVal_byte (tags := tags) (o := (i : Int)) hb' hby (by omega)
      (by have := hs.1; simp only [Int.toNat_natCast]; omega) (by simpa using hu)
    exact ⟨_, by simpa using hrd⟩

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- What a string of the frame gives in the current memory, at the type the pointer
rules need. -/
theorem CStr.read {tags : TypeEnv} {F : PMem} {b : BlockId} {ael el : CTy} {k : IntKind}
    {o q : Int} {sn : Nat} {m : Mem} {atoms : List HProp}
    (hstr : CStr tags F b ael o sn) (hS : St m atoms F) (hel : ByteTy el k)
    (h0 : o ≤ q) (h1 : q ≤ o + sn) :
    ∃ x : BitVec k.bits, readVal tags m b (Int64.ofInt q) el = some (.int k x) ∧
      (x.toNat = 0 ↔ q = o + sn) := by
  obtain ⟨_, ho, blk, hF, hs⟩ := hstr
  have hb := hS.frame_block hF
  obtain ⟨u, hu, hu0⟩ := hs.byte_at (q := q.toNat) (by omega) (by omega)
  obtain ⟨x, hrd, hx⟩ := readVal_byte (tags := tags) hb hel (by omega)
    (by have := hs.1; omega) hu
  exact ⟨x, hrd, by rw [hx, hu0]; omega⟩

/-- Reading a string of the frame does not conflict with modifications of owned atoms. -/
theorem CStr.no_conflict {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {o : Int} {sn : Nat}
    {m : Mem} {atoms : List HProp} {mods : ModSet} (h : CStr tags F b el o sn) (hS : St m atoms F)
    (hm : ModsOwned atoms mods) (off : Int64) (n : Nat) : mods.conflicts b off n = false :=
  h.1.no_conflict hS hm off n

/-- `*p` for a pointer into a string of the frame: the byte read is zero exactly when
`p` is at the terminator. The pointer may point to any one-byte integer type (a `char`
string read through an `unsigned char *`). -/
theorem SafeN.cstr_deref {n : Nat} {pty el ael : CTy} {b : BlockId} {sn : Nat}
    {k : IntKind} {o q : Int} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hstr : CStr prog.tags F b ael o sn)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hmods : mods.conflicts b (Int64.ofInt q) (sizeofTy prog.tags el) = false)
    (h0 : o ≤ q) (h1 : q ≤ o + sn)
    (hk : ∀ x : BitVec k.bits, (x.toNat = 0 ↔ q = o + sn) → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt q)) pty) (.derefF .rval :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨x, hrd, hx⟩ := hstr.read hS hel h0 h1
  refine SafeN.of_exprPure ?_ (hk x hx)
  unfold stepExprPure
  simp [hpty, readSelection_scalar hel.1 hmods hrd]

/-- `p[i]` for a pointer into the buffer of a string of the frame, when `p + i` lies in
the string: the byte read is zero exactly when `p + i` is at the terminator. -/
theorem SafeN.cstr_index {n : Nat} {ity pty el ael : CTy} {b : BlockId} {sn : Nat}
    {kk ka k : IntKind} {bv : BitVec kk.bits} {o p idx : Int} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hstr : CStr prog.tags F b ael o sn) (hby : ByteTy ael ka)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (hmods : mods.conflicts b (Int64.ofInt (p + idx)) (sizeofTy prog.tags el) = false)
    (hp0 : 0 ≤ p) (hp1 : p ≤ o + sn + 1) (h0 : o ≤ p + idx) (h1 : p + idx ≤ o + sn)
    (hk : ∀ x : BitVec k.bits, (x.toNat = 0 ↔ p + idx = o + sn) → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .rval (.ptr b (Int64.ofInt p)) pty :: fs))
        ctx mods) env blks m os kc) := by
  obtain ⟨x, hrd, hx⟩ := hstr.read hS hel h0 h1
  have ho := hstr.nonneg
  obtain ⟨blk, hb, hab⟩ := hstr.1.block hS
  have hlen : o.toNat + sn + 1 ≤ blk.size := by have := hab.1; rw [hby.sizeof] at this; omega
  have hadd := evalPtrAdd_bytes (cfg := cfg) (tags := prog.tags) (el := el) (o := p) (idx := idx) hb
    (hel.sizeof _) hlen hp0 (by omega) (by omega) (by omega)
  refine SafeN.of_exprPure ?_ (hk x hx)
  unfold stepExprPure
  simp only [hpty, hidx.valAsInt, hadd, readSelection_scalar hel.1 hmods hrd, bind,
    Option.bind]
  rfl

end

/-! ## `strlen`, against the libc model -/

/-- Logical variables of a string argument: its block, offset and length. -/
structure StrG where
  b : BlockId
  o : Int
  n : Nat

/-- `strlen(s)`: `s` points to a string of the frame; the result is its length. Nothing
is owned and nothing changes. -/
def strlenSpec : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .int .u64
  ghost := StrG
  pre := fun g args h => args = [.ptr g.b (Int64.ofInt g.o)] ∧ sepList [] h
  ro := fun g _ F => FStr F g.b g.o g.n
  post := fun g _ rv h => (∃ r : BitVec 64, rv = .int .u64 r ∧ r.toNat = g.n) ∧ sepList [] h

private theorem extOk_strlen_inv {b : BlockId} {off : Int64} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "strlen")
    (hargs : args = [.ptr b off]) :
    mB = mA ∧ osB = osA ∧ ∃ len, mA.strlenAt b off = some len ∧
      retA = .int .u64 (BitVec.ofNat 64 len) := by
  cases hext
  case strlen_ok b' off' len _ _ _ =>
    injection hargs with hhead
    injection hhead with hb ho
    subst hb ho
    exact ⟨rfl, rfl, len, by assumption, rfl⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "strlen" = "lseek" ∨ "strlen" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "strlen" = "snprintf" ∨ "strlen" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "strlen" = "snprintf" ∨ "strlen" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

/-- `strlen` of the trusted libc model meets `strlenSpec`, in any program that does not
define a function of that name. -/
theorem strlen_valid {prog : Prog} {cfg : PointerConfig} {G : PMem}
    (hnfn : prog.fns "strlen" = none) (n : Nat) :
    FnValid prog cfg Libc.ExtStep G n "strlen" strlenSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨h0, blk, hF, hs⟩ := hro
  have hb : m.blocks g.b = some blk := hH.2 g.b blk (.inr hF)
  have hlen := strlenAt_of_block hb h0 hs
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · exact fun hub => hub ⟨_, m, os, Libc.ExtOk.strlen_ok g.b _ g.n m os hlen⟩
  · intro ret m' os' hext
    obtain ⟨rfl, rfl, len, hlen', rfl⟩ := extOk_strlen_inv hext rfl rfl
    rw [hlen] at hlen'
    cases hlen'
    refine hk _ _ _ h ⟨⟨_, rfl, ?_⟩, hl⟩ hH
    have h63 : g.n < 2 ^ 63 := by
      have h1 := hs.1
      have h2 := blk.sizeLt
      rw [ptrDiffLimit_val] at h2
      omega
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-! ## `strchr`

The trusted libc model (`Machine.Libc`) has no transition for `strchr`, so a call to it is
undefined behaviour there and no spec can be proven against the model. The spec below
is what C17 7.24.5.2 says about where the result points; a theorem about code that
calls `strchr` takes its validity as a hypothesis. -/

/-- Logical variables of `strchr`: the string and the character searched for. -/
structure StrChrG where
  b : BlockId
  o : Int
  n : Nat
  c : BitVec 32

/-- `strchr(s, c)`: `s` points to a string of the frame. The result is null or points
into the string, terminator included; it can only point to the terminator when `c`
converted to `char` is zero. -/
def strchrSpec : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8)), .int .i32]
  retTy := .ptr (.int .i8)
  ghost := StrChrG
  pre := fun g args h => args = [.ptr g.b (Int64.ofInt g.o), .int .i32 g.c] ∧ sepList [] h
  ro := fun g _ F => FStr F g.b g.o g.n
  post := fun g _ rv h =>
    (rv = .null ∨ ∃ j : Nat, rv = .ptr g.b (Int64.ofInt (g.o + j)) ∧ j ≤ g.n ∧
      (g.c.toNat % 256 ≠ 0 → j < g.n)) ∧ sepList [] h

end C99.Logic
