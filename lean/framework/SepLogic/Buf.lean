import SepLogic.IntOps
import SepLogic.Members

/-!
# Owned Byte Buffers (`SepLogic.Buf`)

`buf kd b sz`: block `b` is owned, writable, `sz` bytes long, and nothing is said about
what it contains. It is the atom of a buffer whose content does not matter for safety:
the sliding window of a decompressor, an output buffer, the block a `malloc` returned.
`heapBlock b sz` is `buf .heap b sz`.

A pointer into such a buffer is `.ptr b (Int64.ofInt o)` with `0 ≤ o ≤ sz`; where the
pointer is stored does not matter. In particular the address of the buffer may be the
content of a member of an owned struct object (`state->window`): the object holds the
pointer value, the buffer is a separate atom, and `state->window + state->wnext` is the
rule `SafeN.obuf_add` applied to the value read from the member.

`memcpy` is given an ownership spec at this level (`memcpySpec`) and the spec is proven
against the trusted libc model (`memcpy_valid`): the destination is an owned buffer, the
source is another owned buffer or a block of the caller's frame, and both come back.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- Block `b` is an owned, writable block of `sz` bytes; its contents are not tracked. -/
def buf (kd : AllocKind) (b : BlockId) (sz : Nat) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = kd ∧ blk.perm = .rw ∧ blk.size = sz

/-- The block an allocator hands out is a buffer on the heap. -/
theorem buf_heap_iff {b : BlockId} {sz : Nat} {h : PMem} : buf .heap b sz h ↔ heapBlock b sz h :=
  Iff.rfl

theorem isBlock_buf {kd : AllocKind} {b : BlockId} {sz : Nat} : IsBlock b (buf kd b sz) := by
  rintro h ⟨blk, rfl, _⟩
  exact ⟨blk, rfl⟩

/-- An owned array or struct object, seen as the bytes it occupies: what `memcpy` into it,
or `free` of it, needs. The content is forgotten. -/
theorem sobj_buf {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {h : PMem} (hs : sobj tags kd b L vals h) :
    ∃ sz, L.size ≤ sz ∧ buf kd b sz h := by
  unfold sobj at hs
  obtain ⟨blk, rfl, hperm, hkind, hob⟩ := hs
  exact ⟨blk.size, hob.size, blk, rfl, hkind, hperm, rfl⟩

/-- `Val.ptr b 0` in the form the buffer rules use. -/
theorem ptr0 (b : BlockId) : Val.ptr b 0 = Val.ptr b (Int64.ofInt 0) := rfl

/-- Replace the atom at position `i` by one it implies. -/
theorem St.imp_at {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat} {A A' : HProp}
    (hS : St m atoms F) (hi : nth? atoms i = some A) (himp : ∀ h, A h → A' h) :
    St m (replaceAt atoms i A') F := by
  obtain ⟨h1, h2, hA, hrest, hd, hH⟩ := hS.focus hi
  exact St.of_replace hi (himp h1 hA) hrest hd hH

/-- The atom of an optional pointer argument: `v` is null and nothing is owned, or `v` is
`p` and `A` is owned. -/
def orNull (v p : Val) (A : HProp) : HProp := fun h =>
  (v = .null ∧ h = PMem.empty) ∨ (v = p ∧ A h)

theorem orNull.cases {v p : Val} {A : HProp} {h : PMem} (hh : orNull v p A h) :
    v = .null ∨ v = p := by
  rcases hh with ⟨hv, _⟩ | ⟨hv, _⟩
  · exact .inl hv
  · exact .inr hv

/-- A null argument owns nothing. -/
theorem orNull.elim_null {p : Val} {A : HProp} {h : PMem} (hp : p ≠ .null)
    (hh : orNull .null p A h) : h = PMem.empty := by
  rcases hh with ⟨_, rfl⟩ | ⟨hv, _⟩
  · rfl
  · exact absurd hv.symm hp

/-- A non-null argument is the object. -/
theorem orNull.elim_ptr {p : Val} {A : HProp} {h : PMem} (hp : p ≠ .null)
    (hh : orNull p p A h) : A h := by
  rcases hh with ⟨hv, _⟩ | ⟨_, hA⟩
  · exact absurd hv hp
  · exact hA

theorem orNull.intro {p : Val} {A : HProp} {h : PMem} (hA : A h) : orNull p p A h :=
  .inr ⟨rfl, hA⟩

/-- A pure fact implied by one atom of a symbolic heap. -/
theorem sepList_fact {atoms : List HProp} {h : PMem} {i : Nat} {A : HProp} {P : Prop}
    (hl : sepList atoms h) (hi : nth? atoms i = some A) (hA : ∀ h, A h → P) : P := by
  obtain ⟨h1, h2, _, _, hA1, _⟩ := (sepList_nth hi).mp hl
  exact hA h1 hA1

/-- A symbolic heap may be listed in any order (at an exit, when the atoms that calls
handed back are not in the order the postcondition lists them: `by c_pick_all`). -/
theorem sepList_pick_all {atoms picked : List HProp} {h : PMem} (hl : sepList atoms h)
    (hp : Pick atoms picked []) : sepList picked h :=
  sep_emp_right.mp (hp.split hl)

/-- What an owned buffer is in the current memory. -/
theorem St.buf_block {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat} {kd : AllocKind}
    {b : BlockId} {sz : Nat} (hS : St m atoms F) (hi : nth? atoms i = some (buf kd b sz)) :
    ∃ blk, m.blocks b = some blk ∧ blk.size = sz ∧ blk.perm = .rw := by
  obtain ⟨h1, h2, ⟨blk, rfl, _, hperm, hsz⟩, _, _, hH⟩ := hS.focus hi
  exact ⟨blk, hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk))), hsz, hperm⟩

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-! ## Pointer arithmetic into an owned buffer -/

/-- `p - i` on a pointer into a byte buffer. -/
theorem applyBinary_bptr_sub {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {el pty ity : CTy} {iv : Val} {kk : IntKind} {o idx : Int} {len : Nat}
    (hb : m.blocks b = some blk) (hpty : pty.unqual = .ptr el) (hity : ity.isPtr = false)
    (hsz : sizeofTy tags el = 1)
    (hidx : valAsInt? iv = some (kk, idx)) (hlen : len ≤ blk.size)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o - idx) (h3 : o - idx ≤ len) :
    applyBinary cfg tags m .sub (.ptr b (Int64.ofInt o)) pty iv ity =
      some (.ptr b (Int64.ofInt (o - idx)), pty.unqual) := by
  have hp : pty.isPtr = true := by simp [CTy.isPtr, hpty]
  have hadd := evalPtrAdd_bytes (cfg := cfg) (tags := tags) (el := el) (idx := -idx) hb hsz hlen
    h0 h1 (by omega) (by omega)
  rw [show o + -idx = o - idx from by omega] at hadd
  unfold applyBinary
  simp [hp, hity, hpty, hidx, hadd]

/-- `p + i` for `p` a pointer into an owned buffer (`i` may be negative). The pointer is
a variable with an equation; the buffer is the atom at position `i`. -/
theorem SafeN.obuf_add {n : Nat} {ity pty el : CTy} {b : BlockId} {kd : AllocKind} {sz : Nat}
    {kk k : IntKind} {bv : BitVec kk.bits} {p : Val} {o idx : Int} {i : Nat}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hp : p = .ptr b (Int64.ofInt o))
    (hi : nth? atoms i = some (buf kd b sz))
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k) (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ o) (h1 : o ≤ sz) (h2 : 0 ≤ o + idx) (h3 : o + idx ≤ sz)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o + idx))) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.binRhsF .add p pty :: fs)) ctx mods)
        env blks m os kc) := by
  subst hp
  obtain ⟨blk, hb, hsz, _⟩ := hS.buf_block hi
  exact SafeN.binop
    (applyBinary_bptr_add hb hpty (hel.sizeof _) hidx.valAsInt (Nat.le_of_eq hsz.symm) h0 h1 h2 h3) hk

/-- `p + i` for `p` the start of an owned buffer (the value of `state->window`, say): the
result is the pointer at offset `i`, with no `0 +` left in it. -/
theorem SafeN.obuf_add0 {n : Nat} {ity pty el : CTy} {b : BlockId} {kd : AllocKind} {sz : Nat}
    {kk k : IntKind} {bv : BitVec kk.bits} {p : Val} {idx : Int} {i : Nat}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hp : p = .ptr b 0)
    (hi : nth? atoms i = some (buf kd b sz))
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k) (hidx : IntOf kk bv idx)
    (h2 : 0 ≤ idx) (h3 : idx ≤ sz)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt idx)) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.binRhsF .add p pty :: fs)) ctx mods)
        env blks m os kc) := by
  refine SafeN.obuf_add (o := 0) hS (hp.trans (ptr0 b)) hi hpty hel hidx (Int.le_refl 0)
    (Int.natCast_nonneg _) (by omega) (by omega) ?_
  rw [Int.zero_add]
  exact hk

/-- `p - i` for `p` a pointer into an owned buffer. -/
theorem SafeN.obuf_sub {n : Nat} {ity pty el : CTy} {b : BlockId} {kd : AllocKind} {sz : Nat}
    {kk k : IntKind} {bv : BitVec kk.bits} {p : Val} {o idx : Int} {i : Nat}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hp : p = .ptr b (Int64.ofInt o))
    (hi : nth? atoms i = some (buf kd b sz))
    (hpty : pty.unqual = .ptr el) (hity : ity.isPtr = false) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ o) (h1 : o ≤ sz) (h2 : 0 ≤ o - idx) (h3 : o - idx ≤ sz)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o - idx))) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.binRhsF .sub p pty :: fs)) ctx mods)
        env blks m os kc) := by
  subst hp
  obtain ⟨blk, hb, hsz, _⟩ := hS.buf_block hi
  exact SafeN.binop
    (applyBinary_bptr_sub hb hpty hity (hel.sizeof _) hidx.valAsInt (Nat.le_of_eq hsz.symm)
      h0 h1 h2 h3) hk

/-- `p - i` for `p` a pointer into a byte buffer of the frame. -/
theorem SafeN.bptr_sub {n : Nat} {ity pty el ael : CTy} {b : BlockId} {len : Nat}
    {kk ka k : IntKind} {bv : BitVec kk.bits} {p : Val} {o idx : Int} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hp : p = .ptr b (Int64.ofInt o))
    (harr : FArr prog.tags F b ael len) (hby : ByteTy ael ka)
    (hpty : pty.unqual = .ptr el) (hity : ity.isPtr = false) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o - idx) (h3 : o - idx ≤ len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o - idx))) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.binRhsF .sub p pty :: fs)) ctx mods)
        env blks m os kc) := by
  subst hp
  obtain ⟨blk, hb, hab⟩ := harr.block hS
  have hlen : len ≤ blk.size := by have := hab.1; rw [hby.sizeof] at this; omega
  exact SafeN.binop
    (applyBinary_bptr_sub hb hpty hity (hel.sizeof _) hidx.valAsInt hlen h0 h1 h2 h3) hk

end

/-! ## `memcpy` -/

/-- The logical variables of `memcpy`: the destination buffer and where in it the copy
goes, where the bytes come from, and how many there are. -/
structure MemcpyG where
  /-- the destination: an owned buffer of `dsz` bytes -/
  dkd : AllocKind
  bd : BlockId
  dsz : Nat
  /-- offset of the destination pointer in it -/
  od : Int
  /-- the block the bytes are read from, and the offset of the source pointer in it -/
  bs : BlockId
  os : Int
  /-- the number of bytes -/
  n : Nat
  /-- `some (kd, sz)`: the source is another buffer the caller owns; `none`: it is a block
  of the caller's frame -/
  src : Option (AllocKind × Nat)

/-- The atoms `memcpy` borrows. -/
def memcpyAtoms (g : MemcpyG) : List HProp :=
  match g.src with
  | none => [buf g.dkd g.bd g.dsz]
  | some p => [buf g.dkd g.bd g.dsz, buf p.1 g.bs p.2]

/-- `memcpy(dest, src, n)`: `dest` points into an owned buffer with room for `n` bytes;
`src` points to `n` bytes of another owned buffer, or of a block of the caller's frame.
What was owned comes back; the content of the buffers is not tracked. The parameter
types are those of the prototype in the translation unit at hand. -/
def memcpySpec (pd ps pn : CTy) : FnSpec where
  paramTys := [pd, ps, pn]
  retTy := .ptr .void
  ghost := MemcpyG
  pre := fun g args h =>
    (∃ nv : BitVec 64, args = [.ptr g.bd (Int64.ofInt g.od), .ptr g.bs (Int64.ofInt g.os),
      .int .u64 nv] ∧ nv.toNat = g.n) ∧
    (0 ≤ g.od ∧ g.od + g.n ≤ g.dsz) ∧ 0 ≤ g.os ∧ (∀ p, g.src = some p → g.os + g.n ≤ p.2) ∧
    sepList (memcpyAtoms g) h
  ro := fun g _ F => g.src = none → ∃ blk, F g.bs = some blk ∧ g.os + g.n ≤ blk.size
  post := fun g _ rv h => rv = .ptr g.bd (Int64.ofInt g.od) ∧ sepList (memcpyAtoms g) h

private theorem extOk_memcpy_inv {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val} {bd bs : BlockId} {od os_ : Int64} {nv : BitVec 64}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "memcpy")
    (hargs : args = [.ptr bd od, .ptr bs os_, .int .u64 nv]) :
    retA = .ptr bd od ∧ osB = osA ∧
      ∃ (n : Nat) (bytes : List MemByte), nv = BitVec.ofNat 64 n ∧
        mA.readBytes bs os_ n = some bytes ∧ mA.writeBytes bd od bytes = some mB := by
  cases hext
  case memcpy_ok bd' bs' od' os' n bytes _ _ _ _ _ _ _ =>
    injection hargs with h1 hargs
    injection hargs with h2 hargs
    injection hargs with h3 _
    cases h1; cases h2
    injection h3 with _ h4
    exact ⟨rfl, rfl, n, bytes, h4.symm, by assumption, by assumption⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "memcpy" = "lseek" ∨ "memcpy" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "memcpy" = "snprintf" ∨ "memcpy" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "memcpy" = "snprintf" ∨ "memcpy" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

private theorem readBytes_some_inv {m : Mem} {b : BlockId} {off : Int64} {n : Nat}
    {bytes : List MemByte} {blk : Block} (hb : m.blocks b = some blk)
    (h : m.readBytes b off n = some bytes) :
    Mem.inBounds blk off n = true ∧ bytes.length = n := by
  unfold Mem.readBytes at h
  simp only [hb, bind, Option.bind] at h
  by_cases hin : Mem.inBounds blk off n = true
  · refine ⟨hin, ?_⟩
    simp only [hin, guard, ↓reduceIte, pure] at h
    injection h with h
    subst h
    simp
  · simp [guard, hin] at h

section
variable {prog : Prog} {cfg : PointerConfig} {G : PMem}

/-- The block-level content of `memcpy` against the model: the destination block `dblk`
is owned and writable, the source block is readable and is another block. Afterwards the
destination is a block of the same kind, permission and size. -/
private theorem memcpy_core {j : Nat} {s : RunState} {fnTy retTy : CTy} {ptys : List CTy}
    {argVals : List (Val × CTy)} {fs : List ExprFrame} {ctx : ExprCtx} {env : Env}
    {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {bd bs : BlockId} {dblk sblk : Block} {h2 F : PMem} {od os_ : Int} {n : Nat} {nv : BitVec 64}
    (hd : stepDet prog cfg s = some (.callFn "memcpy" fnTy argVals fs ctx env blks m os k))
    (hnfn : prog.fns "memcpy" = none)
    (hsig : fnTy.unqual = .fnPtr retTy ptys false)
    (hco : coerceCallArgs m ptys false argVals =
      some [.ptr bd (Int64.ofInt od), .ptr bs (Int64.ofInt os_), .int .u64 nv])
    (hn : nv.toNat = n)
    (hH : Holds m (PMem.union (PMem.single bd dblk) h2) F)
    (hdis : PMem.Disj (PMem.single bd dblk) h2)
    (hperm : dblk.perm = .rw) (hod0 : 0 ≤ od) (hod : od + n ≤ dblk.size)
    (hbs : m.blocks bs = some sblk) (hne : bs ≠ bd) (hos0 : 0 ≤ os_) (hos : os_ + n ≤ sblk.size)
    (hk : ∀ m' dblk', dblk'.kind = dblk.kind → dblk'.perm = dblk.perm → dblk'.size = dblk.size →
      Holds m' (PMem.union (PMem.single bd dblk') h2) F → PMem.Disj (PMem.single bd dblk') h2 →
      SafeN prog cfg Libc.ExtStep j
        (.running (.expr (.ret (.rval (.ptr bd (Int64.ofInt od)) retTy) fs) ctx []) env blks
          m' os k)) :
    SafeN prog cfg Libc.ExtStep j s := by
  have hbd : m.blocks bd = some dblk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self bd dblk)))
  have htod : (Int64.ofInt od).toInt = od :=
    ofInt_off_toInt (n := dblk.size) hod0 (by omega) dblk.sizeLt
  have htos : (Int64.ofInt os_).toInt = os_ :=
    ofInt_off_toInt (n := sblk.size) hos0 (by omega) sblk.sizeLt
  have hins : Mem.inBounds sblk (Int64.ofInt os_) n = true := by
    rw [inBounds_iff, htos]
    exact ⟨hos0, by omega⟩
  have hind : Mem.inBounds dblk (Int64.ofInt od) n = true := by
    rw [inBounds_iff, htod]
    exact ⟨hod0, by omega⟩
  have hnv : BitVec.ofNat 64 n = nv := by
    subst hn
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt nv.isLt
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · -- the model has a transition
    intro hub
    have hrd := readBytes_of_bounds hbs hins
    obtain ⟨m', hwr⟩ := writeBytes_eq_some (bs := (List.range n).map fun i =>
      sblk.bytes ((Int64.ofInt os_).toInt.toNat + i)) hbd hperm (by simpa using hind)
    have hdj : Libc.ptrDisjointOrEq bd (Int64.ofInt od) bs (Int64.ofInt os_) n = true := by
      have : (bd != bs) = true := by
        rw [bne_iff_ne]; exact fun h => hne h.symm
      simp [Libc.ptrDisjointOrEq, this]
    have hok := Libc.ExtOk.memcpy_ok bd bs _ _ n _ m m' os hdj hrd hwr
    rw [hnv] at hok
    exact hub ⟨_, m', os, hok⟩
  · -- and every transition of the model writes `n` bytes into the destination block
    intro ret m' os' hext
    obtain ⟨rfl, rfl, n', bytes, hnv', hrd, hwr⟩ := extOk_memcpy_inv hext rfl rfl
    obtain ⟨hin', hlen⟩ := readBytes_some_inv hbs hrd
    have hb' := writeBytes_blocks_eq hbd hwr
    obtain ⟨hH', hdis'⟩ := hH.update_single hdis (fun x hx => writeBytes_blocks_ne hwr hx) hb'
    refine hk m' _ ?_ ?_ ?_ hH' hdis' <;> rfl

/-- **`memcpy` meets its ownership spec in the trusted libc model**, for any program that
does not define a function of that name. -/
theorem memcpy_valid {pd ps pn : CTy} (hnfn : prog.fns "memcpy" = none) (n : Nat) :
    FnValid prog cfg Libc.ExtStep G n "memcpy" (memcpySpec pd ps pn) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨dkd, bd, dsz, od, bs, os_, cnt, src⟩ := g
  obtain ⟨⟨nv, rfl, hn⟩, ⟨hod0, hod⟩, hos0, hsrc, hl⟩ := hpre
  dsimp only at hn hod0 hod hos0 hsrc hl hro hco hk
  cases src with
  | none =>
    obtain ⟨h1, h2, hdis, rfl, ⟨dblk, rfl, hkd, hperm, hsz⟩, rfl⟩ := hl
    obtain ⟨sblk, hF, hsb⟩ := hro rfl
    dsimp only at hkd hsz hsb hF
    have hbs : m.blocks bs = some sblk := hH.2 bs sblk (.inr hF)
    have hne : bs ≠ bd := by
      rintro rfl
      rcases hH.1 bs with hx | hx
      · rw [PMem.union_some.mpr (.inl (PMem.single_self bs dblk))] at hx; cases hx
      · rw [hF] at hx; cases hx
    refine memcpy_core hd hnfn hsig hco hn hH hdis hperm hod0 (by omega) hbs hne hos0 hsb ?_
    intro m' dblk' hk1 hk2 hk3 hH' hdis'
    exact hk _ m' os _ ⟨rfl, _, _, hdis', rfl, ⟨dblk', rfl, hk1.trans hkd, hk2.trans hperm,
      hk3.trans hsz⟩, rfl⟩ hH'
  | some p =>
    obtain ⟨skd, ssz⟩ := p
    obtain ⟨h1, h2, hdis, rfl, ⟨dblk, rfl, hkd, hperm, hsz⟩,
      ⟨h3, h4, hdis34, rfl, ⟨sblk, rfl, hsk, hsp, hss⟩, rfl⟩⟩ := hl
    dsimp only at hkd hsz hsk hss
    have hne : bs ≠ bd := by
      rintro rfl
      rcases hdis bs with hx | hx
      · rw [PMem.single_self] at hx; cases hx
      · rw [PMem.union_some.mpr (.inl (PMem.single_self bs sblk))] at hx; cases hx
    have hbs : m.blocks bs = some sblk :=
      hH.2 bs sblk (.inl (PMem.union_some.mpr (.inr ⟨PMem.single_ne dblk hne,
        PMem.union_some.mpr (.inl (PMem.single_self bs sblk))⟩)))
    have hsb := hsrc (skd, ssz) rfl
    dsimp only at hsb
    refine memcpy_core hd hnfn hsig hco hn hH hdis hperm hod0 (by omega) hbs hne hos0 (by omega) ?_
    intro m' dblk' hk1 hk2 hk3 hH' hdis'
    exact hk _ m' os _ ⟨rfl, _, _, hdis', rfl, ⟨dblk', rfl, hk1.trans hkd, hk2.trans hperm,
      hk3.trans hsz⟩, ⟨_, _, hdis34, rfl, ⟨sblk, rfl, hsk, hsp, hss⟩, rfl⟩⟩ hH'

end

/-- The memory functions of libc meet their ownership specs in `prog` under `ext`, at the
parameter types `prog` declares them with. -/
structure LibcMem (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (G : PMem)
    (pd ps pn : CTy) : Prop where
  memcpy : ∀ n, FnValid prog cfg ext G n "memcpy" (memcpySpec pd ps pn)

/-- The trusted libc model provides them, for any program that does not define them. -/
theorem LibcMem.of_model {prog : Prog} {cfg : PointerConfig} {G : PMem} {pd ps pn : CTy}
    (h1 : prog.fns "memcpy" = none) : LibcMem prog cfg Libc.ExtStep G pd ps pn :=
  ⟨memcpy_valid h1⟩

/-! ## The executor's rules -/

set_option allowUnsafeReducibility true in
attribute [irreducible] buf

/-- The byte count of a `memcpy`, converted to `size_t` at the call, as a number: the
goal `nv.toNat = n` for `nv` the converted argument. -/
macro "c_count" : tactic =>
  `(tactic| first
    | decide
    | (dsimp only; decide)
    | (simp only [IntKind.signed, IntKind.bits, ofIntCast, Bool.false_eq_true, ↓reduceIte,
         BitVec.toNat_ofInt, Nat.reducePow]
       omega))

/-- A bound of a `memcpy` call: linear arithmetic, after the logical variables of the
spec have been projected out. -/
macro "c_bound" : tactic => `(tactic| first | omega | (dsimp only; omega))

/-- A pointer value in the form `.ptr b (Int64.ofInt o)`. -/
macro "c_ptr_shape" : tactic => `(tactic| first | rfl | exact ptr0 _)

set_option hygiene false in
macro_rules
  | `(tactic| c_step_ext) => `(tactic| (c_top_frame binRhsF; first
    | (apply SafeN.obuf_add0 (hS := hS); (with_reducible rfl); c_nth; rfl; exact ⟨rfl, rfl⟩;
       c_intof; c_side; c_side)
    | (apply SafeN.obuf_add (hS := hS); c_ptr_shape; c_nth; rfl; exact ⟨rfl, rfl⟩; c_intof;
       c_side; c_side; c_side; c_side)
    | (apply SafeN.obuf_sub (hS := hS); c_ptr_shape; c_nth; rfl; rfl; exact ⟨rfl, rfl⟩; c_intof;
       c_side; c_side; c_side; c_side)
    | (apply SafeN.bptr_sub (hS := hS); c_ptr_shape; assumption; exact ⟨rfl, rfl⟩; rfl; rfl;
       exact ⟨rfl, rfl⟩; c_intof; c_side; c_side; c_side; c_side)))

set_option hygiene false in
open Lean in
/-- `c_call_with hval [i, j, …] g pre ro`: as `c_call`, for a function that is not called
through the spec table: `hval : FnValid prog cfg ext G n f S` is given (a libc function
with a spec proven against the model, say). -/
syntax "c_call_with" term:max "[" num,* "]" term:max term:max (colGt term:max)? : tactic

set_option hygiene false in
open Lean in
macro_rules
  | `(tactic| c_call_with $hval [$idxs,*] $g $pre $[$ro]?) => do
    let is := idxs.getElems.map (·.getNat)
    let mut rel : Array Nat := #[]
    for k in [0:is.size] do
      let mut r := is[k]!
      for j in [0:k] do
        if is[j]! < is[k]! then r := r - 1
      rel := rel.push r
    let mut t ← `(Pick.nil)
    for r in rel.reverse do
      t ← `(Pick.cons (i := $(Syntax.mkNumLit (toString r))) rfl $t)
    let roT ← match ro with
      | some r => pure r
      | none => `((fun _ _ => trivial))
    `(tactic| (apply SafeN.call_pick $g (hd := stepDet_callArg_last ..) (hΓ := $hval) (hS := hS)
                 (hG := hG)
               · rfl
               · c_coerce
               · exact $t
               · exact $pre
               · exact $roT
               clear hS; intro rv _ _ hS))

/-- What `memcpy` needs to know about a source in the frame: the block is there and long
enough. A readable byte array of the frame gives it. -/
theorem FArr.readable {tags : TypeEnv} {F F' : PMem} {b : BlockId} {el : CTy} {len : Nat}
    {k : IntKind} {os : Int} {n : Nat} (h : FArr tags F b el len) (hby : ByteTy el k)
    (hsub : PMem.Sub F F') (hle : os + n ≤ len) : ∃ blk, F' b = some blk ∧ os + n ≤ blk.size := by
  obtain ⟨blk, hF, hab⟩ := h
  have := hab.1
  rw [hby.sizeof] at this
  exact ⟨blk, hsub b blk hF, by omega⟩

set_option hygiene false in
/-- `c_memcpy hval [d, s] g`: the call `memcpy(dest, src, n)` when both buffers are owned
atoms, at positions `d` and `s`; `g : MemcpyG` says where the pointers point. The bounds
are left to linear arithmetic. Afterwards both atoms are at the front of the heap. -/
macro "c_memcpy" hval:term:max "[" d:num "," s:num "]" g:term:max : tactic =>
  `(tactic| (
    c_call_with $hval [$d, $s] $g
      (fun _ hh => ⟨⟨_, rfl, by c_count⟩, ⟨by c_bound, by c_bound⟩, by c_bound,
        by rintro _ ⟨⟩; c_bound, hh⟩)
      (fun _ _ h => by cases h)
    obtain ⟨_, ⟨rfl, hl⟩, hre⟩ := hS.head_elim
    replace hS := St.flat_head (hre _ hl)
    clear hre hl
    simp only [memcpyAtoms, List.cons_append, List.nil_append] at hS))

set_option hygiene false in
/-- `c_memcpy_frame hval [d] g ro`: the call `memcpy(dest, src, n)` when the source is a
block of the caller's frame; `ro : ∀ F', PMem.Sub F F' → ∃ blk, F' g.bs = some blk ∧
g.os + g.n ≤ blk.size` (from a readable array: `fun _ hs => harr.readable ⟨rfl, rfl⟩ hs
(by omega)`). -/
macro "c_memcpy_frame" hval:term:max "[" d:num "]" g:term:max ro:term:max : tactic =>
  `(tactic| (
    c_call_with $hval [$d] $g
      (fun _ hh => ⟨⟨_, rfl, by c_count⟩, ⟨by c_bound, by c_bound⟩, by c_bound,
        (by intro _ h; cases h), hh⟩)
      (fun F' hs _ => $ro F' hs)
    obtain ⟨_, ⟨rfl, hl⟩, hre⟩ := hS.head_elim
    replace hS := St.flat_head (hre _ hl)
    clear hre hl
    simp only [memcpyAtoms, List.cons_append, List.nil_append] at hS))

end C99.Logic
