import Libpsl.Proof.Psl.Sep.QueryApi

/-!
# Errno Block Invariant & Owned `ErrnoSlot` Atom (`Libpsl.Proof.Psl.Sep.ErrnoSlot`)

Eliminates all remaining caller-aliasing hypotheses (`hdomNe`, `hhostNe`, `hcookNe`,
`EntryLabelsDisjoint`, `hfnameNe`, `hgl_e`) without narrowing any public contract:
- `ErrnoGlobal4 eBlk m`: `eBlk` is a live 4-byte `.global` `.rw` block in `m` (established by
  `initProg` and preserved across every `ApiAction` and `Step`).
- `ErrnoStateBlk eblk0 blk`: `blk` is a 4-byte `.global` `.rw` block equal either to `eblk0` or
  to `[e, 0, 0, 0]` (`e ≠ 0`), i.e., the exact bytes written by `Libc.writeErrno` for any valid
  single-byte positive Linux x86-64 errno (`0 < code.toInt < 256`, including `ENOMEM = 12` and
  `ERANGE = 34`).
- `ErrnoSlot eBlk eblk0`: ownership atom in `h` carrying `ErrnoStateBlk eblk0 blk` at `eBlk`.
  Because `[e, 0, 0, 0]` (`e ≠ 0`) has concrete bytes at all 4 indices `0..3` and NUL at indices
  `1..3`, `ErrnoSlot` preserves BOTH:
  - `StrBlk` (C-string validity) at every offset `o` that was in bounds of the original string, AND
  - `FBytes` (entry label readability) at every slice `[o, o + n) ⊆ [0, 4)`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec Libpsl.Psl Libpsl.External
open Libpsl.PslSafety

/-! ## 1. `ErrnoGlobal4` & `ErrnoStateBlk` -/

/-- `eBlk` is a live 4-byte read-write global block in `m` (as allocated by `initProg`). -/
def ErrnoGlobal4 (eBlk : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks eBlk = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧ blk.size = 4

theorem ErrnoGlobal4.globalAt {eBlk : BlockId} {m : Mem} (h : ErrnoGlobal4 eBlk m) :
    GlobalAt eBlk m := by
  obtain ⟨blk, hb, hk, _, _⟩ := h
  exact ⟨blk, hb, hk⟩

/-- State of the 4-byte errno block relative to its entry snapshot `eblk0`: either untouched
(`blk = eblk0`) or overwritten by `Libc.writeErrno` with a positive single-byte errno code
(`[e, 0, 0, 0]` with `e ≠ 0`). -/
def ErrnoStateBlk (eblk0 blk : Block) : Prop :=
  blk.kind = .global ∧ blk.perm = .rw ∧ blk.size = 4 ∧
  (blk = eblk0 ∨
    ∃ e : UInt8, e ≠ 0 ∧
      blk.bytes 0 = .byte e ∧ blk.bytes 1 = .byte 0 ∧
      blk.bytes 2 = .byte 0 ∧ blk.bytes 3 = .byte 0)

theorem ErrnoStateBlk.refl {eblk0 : Block}
    (hk : eblk0.kind = .global) (hp : eblk0.perm = .rw) (hsz : eblk0.size = 4) :
    ErrnoStateBlk eblk0 eblk0 :=
  ⟨hk, hp, hsz, .inl rfl⟩

theorem ErrnoStateBlk.trans {b0 b1 b2 : Block}
    (h01 : ErrnoStateBlk b0 b1) (h12 : ErrnoStateBlk b1 b2) :
    ErrnoStateBlk b0 b2 := by
  refine ⟨h12.1, h12.2.1, h12.2.2.1, ?_⟩
  rcases h12.2.2.2 with rfl | hbytes
  · exact h01.2.2.2
  · exact .inr hbytes

/-- `encodeInt .i32` on a positive single-byte errno yields `[.byte e, .byte 0, .byte 0, .byte 0]`
with `e ≠ 0`. -/
theorem encodeInt_i32_small_pos (code : Int32) (hpos : 0 < code.toInt) (hlt : code.toInt < 256) :
    ∃ e : UInt8, e ≠ 0 ∧
      Mem.encodeInt .i32 (BitVec.ofInt 32 code.toInt) =
        [.byte e, .byte 0, .byte 0, .byte 0] := by
  let bv : BitVec IntKind.i32.bits := BitVec.ofInt 32 code.toInt
  have hnat : bv.toNat = code.toInt.toNat := by
    simp only [bv, IntKind.bits, BitVec.toNat_ofInt]
    omega
  have h1 : 0 < bv.toNat := by omega
  have h2 : bv.toNat < 256 := by omega
  let e : UInt8 := UInt8.ofNat (bv.toNat % 256)
  have heNe : e ≠ 0 := by
    intro h0
    have htn : e.toNat = 0 := congrArg UInt8.toNat h0
    simp only [e, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h2] at htn
    omega
  have hdiv8 : bv.toNat >>> 8 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hdiv16 : bv.toNat >>> 16 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hdiv24 : bv.toNat >>> 24 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  refine ⟨e, heNe, ?_⟩
  change Mem.encodeInt .i32 bv = [.byte e, .byte 0, .byte 0, .byte 0]
  have hrange : List.range IntKind.i32.bytes = [0, 1, 2, 3] := rfl
  unfold Mem.encodeInt
  rw [hrange]
  simp only [List.map_cons, List.map_nil, Nat.mul_zero, Nat.shiftRight_zero,
    Nat.mul_one, show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl]
  rw [hdiv8, hdiv16, hdiv24]
  rfl

/-- Any `Libc.writeErrno` with `0 < code.toInt < 256` updates `eBlk` while preserving
`ErrnoStateBlk eblk0` and leaving all other blocks unchanged. -/
theorem ErrnoStateBlk.writeErrno {eBlk : BlockId} {eblk0 blk : Block} {m m' : Mem}
    {os : OSState} {code : Int32}
    (hos : os.errnoBlk = eBlk) (hmb : m.blocks eBlk = some blk)
    (hst : ErrnoStateBlk eblk0 blk)
    (hpos : 0 < code.toInt) (hlt : code.toInt < 256)
    (hwr : Libc.writeErrno m os code = some m') :
    ∃ blk', m'.blocks eBlk = some blk' ∧ ErrnoStateBlk eblk0 blk' ∧
      ∀ x, x ≠ eBlk → m'.blocks x = m.blocks x := by
  obtain ⟨e, heNe, henc⟩ := encodeInt_i32_small_pos code hpos hlt
  unfold Libc.writeErrno at hwr
  rw [hos, henc] at hwr
  have hblk' := writeBytes_blocks_eq hmb hwr
  refine ⟨_, hblk', ⟨hst.1, hst.2.1, hst.2.2.1, .inr ⟨e, heNe, ?_, ?_, ?_, ?_⟩⟩,
    fun x hne => writeBytes_blocks_ne hwr hne⟩ <;>
    simp [Int64.toInt_zero]

/-- If `eblk0` (size 4) has a valid `StrBlk` at offset `o`, then ANY block `blk` satisfying
`ErrnoStateBlk eblk0 blk` STILL has a valid `StrBlk` at offset `o`. -/
theorem ErrnoStateBlk.strBlk_of_lt4 {eblk0 blk : Block} {o : Nat}
    (hst : ErrnoStateBlk eblk0 blk) (hlt : o < 4)
    (h0 : ∃ sn0, StrBlk eblk0 o sn0) :
    ∃ sn, StrBlk blk o sn ∧ o + sn < 4 := by
  rcases hst.2.2.2 with rfl | ⟨e, heNe, hb0, hb1, hb2, hb3⟩
  · obtain ⟨sn0, hs0⟩ := h0
    exact ⟨sn0, hs0, by have := hs0.1; have := hst.2.2.1; omega⟩
  · have hsz4 : blk.size = 4 := hst.2.2.1
    match o with
    | 0 =>
      refine ⟨1, ⟨by omega, fun j hj => ?_, by simpa using hb1⟩, by omega⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨e, by simpa using hb0, heNe⟩
    | 1 => exact ⟨0, ⟨by omega, fun _ hj => by omega, by simpa using hb1⟩, by omega⟩
    | 2 => exact ⟨0, ⟨by omega, fun _ hj => by omega, by simpa using hb2⟩, by omega⟩
    | 3 => exact ⟨0, ⟨by omega, fun _ hj => by omega, by simpa using hb3⟩, by omega⟩
    | _ + 4 => omega

/-- Any `FBytes` slice within `eblk0` (`o.toNat + n ≤ 4`) remains valid in any `blk` satisfying
`ErrnoStateBlk eblk0 blk`. -/
theorem ErrnoStateBlk.bytes_at {eblk0 blk : Block} {i : Nat}
    (hst : ErrnoStateBlk eblk0 blk) (hi : i < 4)
    (h0 : ∃ u : UInt8, eblk0.bytes i = .byte u) :
    ∃ u : UInt8, blk.bytes i = .byte u := by
  rcases hst.2.2.2 with rfl | ⟨e, _, hb0, hb1, hb2, hb3⟩
  · exact h0
  · match i with
    | 0 => exact ⟨e, hb0⟩
    | 1 => exact ⟨0, hb1⟩
    | 2 => exact ⟨0, hb2⟩
    | 3 => exact ⟨0, hb3⟩
    | _ + 4 => omega

/-- `ErrnoStrValid eblk0 o sn0 blk od`: offset `od` into the 4-byte errno block `blk`
(which evolved from `eblk0` with original C-string `[o, o + sn0]`) is ALWAYS a valid C-string
starting offset, preserved both by `Libc.writeErrno` (for `0 < code < 256`) and by advancing
`od ↦ od + j + 1` past any non-NUL byte (`j < sn`). -/
def ErrnoStrValid (eblk0 : Block) (o : Int) (sn0 : Nat) (blk : Block) (od : Int) : Prop :=
  blk.kind = .global ∧ blk.perm = .rw ∧ blk.size = 4 ∧
  ((blk = eblk0 ∧ o ≤ od ∧ od ≤ o + sn0) ∨
   (0 ≤ od ∧ od < 4 ∧
     ∃ e : UInt8, e ≠ 0 ∧
       blk.bytes 0 = .byte e ∧ blk.bytes 1 = .byte 0 ∧
       blk.bytes 2 = .byte 0 ∧ blk.bytes 3 = .byte 0))

theorem ErrnoStrValid.toErrnoStateBlk {eblk0 blk : Block} {o od : Int} {sn0 : Nat}
    (h : ErrnoStrValid eblk0 o sn0 blk od) : ErrnoStateBlk eblk0 blk := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rcases h.2.2.2 with ⟨rfl, _, _⟩ | ⟨_, _, he⟩
  · exact .inl rfl
  · exact .inr he

theorem ErrnoStrValid.init {eblk0 : Block} {o : Int} {sn0 : Nat}
    (hk : eblk0.kind = .global) (hp : eblk0.perm = .rw) (hsz : eblk0.size = 4) :
    ErrnoStrValid eblk0 o sn0 eblk0 o :=
  ⟨hk, hp, hsz, .inl ⟨rfl, Int.le_refl o, by omega⟩⟩

theorem ErrnoStrValid.bounds {eblk0 blk : Block} {o od : Int} {sn0 : Nat}
    (h0 : 0 ≤ o) (hs0 : StrBlk eblk0 o.toNat sn0) (hsz0 : eblk0.size = 4)
    (h : ErrnoStrValid eblk0 o sn0 blk od) : 0 ≤ od ∧ od < 4 := by
  rcases h.2.2.2 with ⟨_, h1, h2⟩ | ⟨h1, h2, _⟩
  · have := hs0.1; omega
  · exact ⟨h1, h2⟩

theorem ErrnoStrValid.strBlk {eblk0 blk : Block} {o od : Int} {sn0 : Nat}
    (h0 : 0 ≤ o) (hs0 : StrBlk eblk0 o.toNat sn0) (hsz0 : eblk0.size = 4)
    (h : ErrnoStrValid eblk0 o sn0 blk od) :
    ∃ sn, StrBlk blk od.toNat sn ∧ od + sn < 4 ∧
      (∀ j : Nat, j < sn → ErrnoStrValid eblk0 o sn0 blk (od + j + 1)) := by
  have hbd := h.bounds h0 hs0 hsz0
  rcases h.2.2.2 with ⟨hEq, h1, h2⟩ | ⟨_, _, e, heNe, hb0, hb1, hb2, hb3⟩
  · subst hEq
    have htail : StrBlk blk od.toNat (o + sn0 - od).toNat := by
      have hs1 := hs0.1
      refine ⟨by omega, fun j hj => ?_, ?_⟩
      · have hidx : od.toNat + j = o.toNat + ((od - o).toNat + j) := by omega
        rw [hidx]; exact hs0.2.1 ((od - o).toNat + j) (by omega)
      · have hidx : od.toNat + (o + sn0 - od).toNat = o.toNat + sn0 := by omega
        rw [hidx]; exact hs0.2.2
    exact ⟨(o + sn0 - od).toNat, htail, by have := hs0.1; omega,
      fun j hj => ⟨h.1, h.2.1, h.2.2.1, .inl ⟨rfl, by omega, by omega⟩⟩⟩
  · have hsz4 : blk.size = 4 := h.2.2.1
    have hcase : ∀ k : Nat, k < 4 → ∃ sn, StrBlk blk k sn ∧ k + sn < 4 := by
      intro k hk
      match k with
      | 0 =>
        refine ⟨1, ⟨by omega, fun j hj => ?_, by simpa using hb1⟩, by omega⟩
        have hj0 : j = 0 := by omega
        rw [hj0, Nat.add_zero]
        exact ⟨e, hb0, heNe⟩
      | 1 => exact ⟨0, ⟨by omega, fun _ hj => by omega, by simpa using hb1⟩, by omega⟩
      | 2 => exact ⟨0, ⟨by omega, fun _ hj => by omega, by simpa using hb2⟩, by omega⟩
      | 3 => exact ⟨0, ⟨by omega, fun _ hj => by omega, by simpa using hb3⟩, by omega⟩
      | _ + 4 => omega
    obtain ⟨sn, hsn, hlt⟩ := hcase od.toNat (by omega)
    exact ⟨sn, hsn, by omega,
      fun j hj => ⟨h.1, h.2.1, h.2.2.1, .inr ⟨by omega, by omega, e, heNe, hb0, hb1, hb2, hb3⟩⟩⟩

theorem ErrnoStrValid.advanceState {eblk0 blk blk' : Block} {o od : Int} {sn0 : Nat}
    (h0 : 0 ≤ o) (hs0 : StrBlk eblk0 o.toNat sn0) (hsz0 : eblk0.size = 4)
    (h : ErrnoStrValid eblk0 o sn0 blk od) (hst : ErrnoStateBlk blk blk') :
    ErrnoStrValid eblk0 o sn0 blk' od := by
  have hbd := h.bounds h0 hs0 hsz0
  rcases hst.2.2.2 with rfl | he
  · exact h
  · exact ⟨hst.1, hst.2.1, hst.2.2.1, .inr ⟨hbd.1, hbd.2, he⟩⟩

/-! ## 2. Owned `ErrnoSlot` Atom & `malloc` / `QueryCtxOk` Bridges -/

/-- Owned separation-logic atom holding the 4-byte errno block `eBlk` with invariant
`ErrnoStateBlk eblk0`. -/
def ErrnoSlot (eBlk : BlockId) (eblk0 : Block) (h : PMem) : Prop :=
  ∃ blk, h = PMem.single eBlk blk ∧ ErrnoStateBlk eblk0 blk

theorem isBlock_errnoSlot {eBlk : BlockId} {eblk0 : Block} :
    IsBlock eBlk (ErrnoSlot eBlk eblk0) :=
  fun _ ⟨blk, h, _⟩ => ⟨blk, h⟩

/-- `malloc(size_t)` taking `ErrnoSlot eBlk eblk0` (with ghost snapshot `eblk0 : Block`) in the
owned heap `h`, with ZERO frame restriction (`NoGlobalAt` not needed!). -/
def mallocErrnoSlotSpec (eBlk : BlockId) : FnSpec where
  paramTys := [.typedef "size_t" (.int .u64)]
  retTy := .ptr .void
  ghost := Block
  pre := fun eblk0 args h =>
    (∃ n : BitVec 64, args = [.int .u64 n]) ∧ sepList [ErrnoSlot eBlk eblk0] h
  post := fun eblk0 args rv h =>
    (rv = .null ∧ sepList [ErrnoSlot eBlk eblk0] h) ∨
    ∃ (b : BlockId) (n : BitVec 64), args = [.int .u64 n] ∧ rv = .ptr b 0 ∧
      sepList [ErrnoSlot eBlk eblk0, heapBlock b n.toNat] h

private theorem extOk_malloc_inv_slot {n : BitVec 64} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "malloc")
    (hargs : args = [.int .u64 n]) :
    osB = osA ∧
      ((retA = .null ∧ mB = mA) ∨
       (retA = .ptr mA.nextBlock 0 ∧ mA.blocks mA.nextBlock = none ∧
         ∃ blk, mB.blocks mA.nextBlock = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
           blk.size = n.toNat ∧ ∀ b, b ≠ mA.nextBlock → mB.blocks b = mA.blocks b)) := by
  cases hext
  case malloc_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  case malloc_ok k hsz base hba bid halloc =>
    injection hargs with hhead; injection hhead with _ hbv
    have hkn : k = n.toNat := by
      have hto := congrArg BitVec.toNat hbv
      have hlt64 : k < 2 ^ 64 := Nat.lt_trans hsz (by rw [ptrDiffLimit_val]; decide)
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using hto
    subst hkn
    have hbid : bid = mA.nextBlock := (congrArg Prod.fst halloc).symm
    have hmB : mB = (mA.alloc n.toNat 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba).2 :=
      (congrArg Prod.snd halloc).symm
    subst hbid hmB
    exact ⟨rfl, .inr ⟨rfl, mA.fresh _ (Nat.le_refl _), _,
      alloc_blocks_eq _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl,
      fun b hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "malloc" = "lseek" ∨ "malloc" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn; exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn; exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

/-- `malloc` is valid against `mallocErrnoSlotSpec eBlk` under `CoreLibcContracts.malloc`. -/
theorem malloc_errnoSlot_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {eBlk : BlockId}
    (hnfn : prog.fns "malloc" = none)
    (hok : ∀ args m os ret m' os', ext "malloc" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ MallocOk args m os ret m' os')
    (hub : ∀ args m os, ext "malloc" args m os .ub →
      ¬ ∃ ret m' os', MallocOk args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "malloc" (mallocErrnoSlotSpec eBlk) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args eblk0 h F hd hsig hco hpre _ hH _ hk
  obtain ⟨⟨bv, rfl⟩, hl⟩ := hpre
  have hes : ErrnoSlot eBlk eblk0 h := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨eblk, rfl, hest⟩ := hes
  have hmb : m.blocks eBlk = some eblk := hH.block (PMem.single_self eBlk eblk)
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨.null, m, os, rfl, .inl ⟨rfl, .inl rfl⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, rfl, hcase⟩ := hok _ _ _ _ _ _ hext
    rcases hcase with ⟨rfl, herr⟩ | ⟨b, off, rfl, hlib⟩
    · rcases herr with rfl | ⟨hwr, _⟩
      · exact hk _ _ _ (PMem.single eBlk eblk) (.inl ⟨rfl, hl⟩) hH
      · obtain ⟨eblk', hmb', hest', hother⟩ :=
          hest.writeErrno hos hmb (by decide) (by decide) hwr
        have hH' : Holds m' (PMem.single eBlk eblk') F := by
          refine ⟨?_, ?_⟩
          · intro x
            rcases hH.1 x with h1 | h2
            · by_cases hx : x = eBlk
              · subst hx; simp [PMem.single] at h1
              · exact .inl (by simp [PMem.single, hx])
            · exact .inr h2
          · intro x bx hmem
            rcases hmem with h1 | h2
            · by_cases hx : x = eBlk
              · subst hx; rw [PMem.single_self] at h1; cases h1; exact hmb'
              · simp [PMem.single, hx] at h1
            · have hne : x ≠ eBlk := by
                intro heq; subst x
                rcases hH.1 eBlk with ha | hb
                · simp [PMem.single] at ha
                · rw [hb] at h2; cases h2
              rw [hother x hne]; exact hH.2 x bx (.inr h2)
        have hl' : sepList [ErrnoSlot eBlk eblk0] (PMem.single eBlk eblk') :=
          sep_emp_right.mpr ⟨eblk', rfl, hest'⟩
        exact hk _ _ _ (PMem.single eBlk eblk') (.inl ⟨rfl, hl'⟩) hH'
    · obtain ⟨_, hcase2⟩ := extOk_malloc_inv_slot (n := bv) hlib rfl rfl
      rcases hcase2 with ⟨hnull, _⟩ | ⟨hptr, hfresh, blk, hblk, hkind, hperm, hsize, hother⟩
      · cases hnull
      · cases hptr
        obtain ⟨hH', hdisj⟩ := hH.add_fresh hfresh hother hblk
        have hH'' : Holds m' (PMem.union (PMem.single eBlk eblk) (PMem.single m.nextBlock blk)) F := by
          rw [PMem.union_comm hdisj.symm]; exact hH'
        have hhb : heapBlock m.nextBlock bv.toNat (PMem.single m.nextBlock blk) :=
          ⟨blk, rfl, hkind, hperm, hsize⟩
        have hsep : sepList [ErrnoSlot eBlk eblk0, heapBlock m.nextBlock bv.toNat]
            (PMem.union (PMem.single eBlk eblk) (PMem.single m.nextBlock blk)) :=
          ⟨PMem.single eBlk eblk, PMem.single m.nextBlock blk, hdisj.symm, rfl,
            ⟨eblk, rfl, hest⟩, sep_emp_right.mpr hhb⟩
        exact hk _ _ _ _ (.inr ⟨m.nextBlock, bv, rfl, rfl, hsep⟩) hH''

/-! ## 3. Bridging `Contract.contextValid` into `F ∪ ErrnoSlot` (Zero `EntryLabelsDisjoint`) -/

/-- Whenever `Contract.contextValid` holds in `m` with `ErrnoGlobal4 eBlk m` (`m.blocks eBlk = some eblk0`)
and `F = frameOutside m (freshErrno view m)`, lending ANY `blk` satisfying `ErrnoStateBlk eblk0 blk`
into `F` yields `QueryCtxOk` in `PMem.union (PMem.single eBlk blk) F` — with NO `EntryLabelsDisjoint`! -/
theorem queryCtxOk_with_errnoSlot {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {view : Libpsl.Contract.ApiView} {bBuiltin pb : BlockId} {po : Int64}
    {eblk0 blk : Block}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hviewBuilt : ∀ x, view.builtin x ↔ x = bBuiltin)
    (he0 : m.blocks view.errnoBlock = some eblk0)
    (he0sz : eblk0.size = 4)
    (he0k : eblk0.kind = .global)
    (hst : ErrnoStateBlk eblk0 blk)
    (hctx : Contract.contextValid prog.tags view m (.ptr pb po)) :
    QueryCtxOk prog.tags bBuiltin pb po
      (PMem.union (PMem.single view.errnoBlock blk) (frameOutside m (Contract.freshErrno view m))) := by
  let F := frameOutside m (Contract.freshErrno view m)
  let F' := PMem.union (PMem.single view.errnoBlock blk) F
  have hFeNone : F view.errnoBlock = none :=
    frameOutside_of_allowed (Or.inr rfl)
  have hSub : PMem.Sub F F' := fun x bx hFx => by
    have hne : x ≠ view.errnoBlock := by
      intro heq; subst heq; rw [hFeNone] at hFx; cases hFx
    exact PMem.union_some.mpr (.inr ⟨by simp [PMem.single, hne], hFx⟩)
  have hgl : GlobalAt view.errnoBlock m := ⟨eblk0, he0, he0k⟩
  have hFHeap : ∀ b bblk, m.blocks b = some bblk → bblk.kind = .heap → F' b = some bblk := by
    intro b bblk hmb hk
    have hne : b ≠ view.errnoBlock := by
      intro heq; subst heq; rw [he0] at hmb; cases hmb; rw [hk] at he0k; cases he0k
    have hFb : F b = some bblk := by
      dsimp only [F]
      rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hne]), hmb]
    exact hSub b bblk hFb
  -- Case split on `contextValid`: builtin vs loaded
  rcases hctx with ⟨b', hp, hbi⟩ | hloaded
  · cases hp
    exact ⟨rfl, .inl ((hviewBuilt pb).mp hbi)⟩
  · -- Loaded context: use `queryCtxOk_of_contextValid` on `m` with modified `eblk`?
    -- Directly: build `QueryCtxOk` via a clean `m'` where `eBlk` is replaced by `blk`,
    -- or directly prove `QueryCtxOk` in `F'`.
    have hm1 : ∀ b bblk, m.blocks b = some bblk → b ≠ view.errnoBlock → F' b = some bblk := by
      intro b bblk hmb hne
      have hFb : F b = some bblk := by
        dsimp only [F]
        rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hne]), hmb]
      exact hSub b bblk hFb
    -- Replace `m.blocks view.errnoBlock` with `some blk`: every heap block is untouched,
    -- and every label readable in `m` at `view.errnoBlock` is STILL readable in `m'`!
    let m' : Mem := {
      blocks := fun b => if b = view.errnoBlock then some blk else m.blocks b
      nextBlock := m.nextBlock
      fresh := fun b hb => by
        have hne : b ≠ view.errnoBlock :=
          Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some he0) hb)
        simp [hne, m.fresh b hb]
    }
    have hm'F' : ∀ b bblk, m'.blocks b = some bblk → F' b = some bblk := by
      intro b bblk hb'
      dsimp only [m'] at hb'
      by_cases heq : b = view.errnoBlock
      · subst heq
        simp only [↓reduceIte, Option.some.injEq] at hb'
        subst hb'
        exact PMem.union_some.mpr (.inl (PMem.single_self _ _))
      · simp only [heq, ↓reduceIte] at hb'
        exact hm1 b bblk hb' heq
    have hm'Heap : ∀ b bblk, m.blocks b = some bblk → bblk.kind = .heap → m'.blocks b = some bblk := by
      intro b bblk hmb hk
      have hne : b ≠ view.errnoBlock := by
        intro heq; subst heq; rw [he0] at hmb; cases hmb; rw [hk] at he0k; cases he0k
      simp [m', hne, hmb]
    have hrdEq : ∀ b bblk off ty, m.blocks b = some bblk → bblk.kind = .heap →
        readVal prog.tags m' b off ty = readVal prog.tags m b off ty := by
      intro b bblk off ty hmb hk
      have hne : b ≠ view.errnoBlock := by
        intro heq; subst heq; rw [he0] at hmb; cases hmb; rw [hk] at he0k; cases he0k
      unfold readVal Mem.readBytes
      simp [m', hne]
    have hfldEq : ∀ b bblk off sty fn, m.blocks b = some bblk → bblk.kind = .heap →
        Contract.field? prog.tags m' (.ptr b off) sty fn =
          Contract.field? prog.tags m (.ptr b off) sty fn := by
      intro b bblk off sty fn hmb hk
      unfold Contract.field?
      cases fieldLayout? prog.tags sty fn with
      | none => rfl
      | some p => exact hrdEq b bblk _ _ hmb hk
    have hnatEq : ∀ b bblk off sty fn, m.blocks b = some bblk → bblk.kind = .heap →
        Contract.natField? prog.tags m' (.ptr b off) sty fn =
          Contract.natField? prog.tags m (.ptr b off) sty fn := by
      intro b bblk off sty fn hmb hk
      unfold Contract.natField?
      rw [hfldEq b bblk off sty fn hmb hk]
    have hslotEq : ∀ b bblk off i, m.blocks b = some bblk → bblk.kind = .heap →
        Contract.vectorSlot? prog.tags m' (.ptr b off) i =
          Contract.vectorSlot? prog.tags m (.ptr b off) i := by
      intro b bblk off i hmb hk
      unfold Contract.vectorSlot?
      exact hrdEq b bblk _ _ hmb hk
    have hreadKeep : ∀ p n, Readable m p n → Readable m' p n := by
      intro p n ⟨lb, lo, lblk, hp, hlb, hin, hconc⟩
      by_cases heq : lb = view.errnoBlock
      · subst heq
        rw [he0] at hlb; cases hlb
        have hsz4 : blk.size = 4 := hst.2.2.1
        have hto : 0 ≤ lo.toInt ∧ lo.toInt.toNat + n ≤ 4 := by
          have := inBounds_iff.mp hin; omega
        refine ⟨view.errnoBlock, lo, blk, hp, by simp [m'], by rw [inBounds_iff]; omega, ?_⟩
        intro i hi
        exact hst.bytes_at (by omega) (hconc i hi)
      · exact ⟨lb, lo, lblk, hp, by simp [m', heq, hlb], hin, hconc⟩
    have hloaded' : Contract.loadedContextValid prog.tags m' (.ptr pb po) := by
      obtain ⟨hctxObj, cb, hcbPtr, dafsa, suffixes, hdaf, hsuf, hns, hne, hnw, hback⟩ := hloaded
      obtain ⟨cb', cblk, hcbEq, hcbM, hcbH, hcbIn, hcbAl⟩ := hctxObj
      cases hcbPtr; cases hcbEq
      refine ⟨⟨pb, cblk, rfl, hm'Heap pb cblk hcbM hcbH, hcbH, hcbIn, hcbAl⟩,
        pb, rfl, dafsa, suffixes,
        by rwa [hfldEq pb cblk 0 _ _ hcbM hcbH],
        by rwa [hfldEq pb cblk 0 _ _ hcbM hcbH],
        by obtain ⟨n, hn⟩ := hns; exact ⟨n, by rwa [hnatEq pb cblk 0 _ _ hcbM hcbH]⟩,
        by obtain ⟨n, hn⟩ := hne; exact ⟨n, by rwa [hnatEq pb cblk 0 _ _ hcbM hcbH]⟩,
        by obtain ⟨n, hn⟩ := hnw; exact ⟨n, by rwa [hnatEq pb cblk 0 _ _ hcbM hcbH]⟩, ?_⟩
      rcases hback with ⟨hdafNull, hsufCase, hEntNe, hRuleNe⟩ | ⟨hsufNull, hdafNe, n, hdafSz, ⟨db, dblk, hdEq, hdbNe, hdbM, hdbH⟩, hdRead⟩
      · refine .inl ⟨hdafNull, ?_, ?_, ?_⟩
        · rcases hsufCase with hsn | ⟨hv, hvbNe⟩
          · exact .inl hsn
          · refine .inr ⟨?_, hvbNe⟩
            obtain ⟨hvObj, cap, count, entries, vb, ab, hvEq, heEq, hvab, hcmp, hmax, hcur, hcle,
              hent, ⟨ablk, habM, habH, habIn, habAl⟩, hslots⟩ := hv
            obtain ⟨vb', vblk, hvbEq, hvbM, hvbH, hvbIn, hvbAl⟩ := hvObj
            have hv0 : suffixes = .ptr vb' 0 := hvbEq
            subst hv0
            have hvbEq2 : vb = vb' := by cases hvEq; rfl
            subst hvbEq2
            have hent0 : entries = .ptr ab 0 := by cases heEq; rfl
            subst hent0
            refine ⟨⟨vb, vblk, rfl, hm'Heap vb vblk hvbM hvbH, hvbH, hvbIn, hvbAl⟩,
              cap, count, .ptr ab 0, vb, ab, rfl, rfl, hvab,
              by rwa [hfldEq vb vblk 0 _ _ hvbM hvbH],
              by rwa [hnatEq vb vblk 0 _ _ hvbM hvbH],
              by rwa [hnatEq vb vblk 0 _ _ hvbM hvbH],
              hcle,
              by rwa [hfldEq vb vblk 0 _ _ hvbM hvbH],
              ⟨ablk, hm'Heap ab ablk habM habH, habH, habIn, habAl⟩, ?_⟩
            intro i hi
            obtain ⟨rule, hsl, hentR, hneV, hneA, huniq⟩ := hslots i hi
            obtain ⟨⟨rb, rblk, hrbEq, hrbM, hrbH, hrbIn, hrbAl⟩, label, len, nlab, flags, hlab, hlen, hrbRead, hnlab, hflags⟩ := hentR
            subst hrbEq
            refine ⟨.ptr rb 0, by rwa [hslotEq ab ablk 0 i habM habH],
              ⟨⟨rb, rblk, rfl, hm'Heap rb rblk hrbM hrbH, hrbH, hrbIn, hrbAl⟩,
                label, len, nlab, flags,
                by rwa [hfldEq rb rblk 0 _ _ hrbM hrbH],
                by rwa [hnatEq rb rblk 0 _ _ hrbM hrbH],
                hreadKeep label (len + 1) hrbRead,
                by rwa [hfldEq rb rblk 0 _ _ hrbM hrbH],
                by rwa [hfldEq rb rblk 0 _ _ hrbM hrbH]⟩,
              hneV, hneA, fun j hj prev hprev => huniq j hj prev (by rwa [hslotEq ab ablk 0 j habM habH] at hprev)⟩
        · intro v entries eb ⟨hvEq, hfe, hba⟩
          subst hvEq
          rcases hsufCase with hsn | ⟨hv, _⟩
          · subst hsn; simp [Contract.field?] at hfe
          · obtain ⟨⟨vb, vblk, hvbEq, hvbM, hvbH, _, _⟩, _⟩ := hv
            subst hvbEq
            exact hEntNe (.ptr vb 0) entries eb ⟨rfl, by rwa [hfldEq vb vblk 0 _ _ hvbM hvbH] at hfe, hba⟩
        · intro v entries count i rule rb ⟨hvEq, hfc, hfe, hi, hsl, hba⟩
          subst hvEq
          rcases hsufCase with hsn | ⟨hv, _⟩
          · subst hsn; simp [Contract.natField?, Contract.field?] at hfc
          · obtain ⟨⟨vb, vblk, hvbEq, hvbM, hvbH, _, _⟩, _, _, _, _, ab, _, heEq, _, _, _, _, _, hent, ⟨ablk, habM, habH, _, _⟩, _⟩ := hv
            subst hvbEq
            have hfe0 : Contract.field? prog.tags m (.ptr vb 0) Contract.vectorTy "entry" = some entries := by
              rwa [hfldEq vb vblk 0 _ _ hvbM hvbH] at hfe
            have heEq2 : entries = .ptr ab 0 := by rw [hent] at hfe0; cases hfe0; exact heEq
            subst heEq2
            exact hRuleNe (.ptr vb 0) (.ptr ab 0) count i rule rb
              ⟨rfl, by rwa [hnatEq vb vblk 0 _ _ hvbM hvbH] at hfc, hfe0, hi,
               by rwa [hslotEq ab ablk 0 i habM habH] at hsl, hba⟩
      · exact .inr ⟨hsufNull, hdafNe, n,
          by rwa [hnatEq pb cblk 0 _ _ hcbM hcbH],
          ⟨db, dblk, hdEq, hdbNe, hm'Heap db dblk hdbM hdbH, hdbH⟩,
          hreadKeep dafsa n hdRead⟩
    exact queryCtxOk_of_contextValid init hviewBuilt
      (fun b bblk hb _ => hm'F' b bblk hb)
      (fun _ _ _ _ _ lb _ _ _ _ _ _ _ bblk hb => hm'F' lb bblk hb)
      (.inr hloaded')

/-! ## 4. `ErrnoGlobal4` from `initProg` -/

/-- `initProg Libpsl.allFiles` allocates `os0.errnoBlk` as a 4-byte `.global` `.rw` block. -/
theorem errnoGlobal4_of_initProg {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    ErrnoGlobal4 os0.errnoBlk m0 := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, halloc, hg, hs, _, hm02, hosE, _, _⟩ :=
    Libpsl.Proof.initProg_stages init
  have hstatEq : m2 = m1 := by
    have hno : ∀ f ∈ ((Libpsl.allFiles.flatMap (·.items)).filterMap fun
        | .fnDef f => some f | _ => none), collectFnStatics f.body = [] :=
      Libpsl.Proof.allFiles_noStatics
    clear init halloc hg hm02 hosE
    let rec go {idx ns : Nat} {m m' : Mem} {acc acc' : List (String × Env)} {fs : List FnDef}
        (hf : ∀ f ∈ fs, collectFnStatics f.body = [])
        (h : initProg.initStatics sb lb (progOfTUs Libpsl.allFiles) env1 idx ns m acc fs = some (acc', m')) :
        m' = m := by
      cases fs with
      | nil => simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
      | cons f rest =>
        unfold initProg.initStatics at h
        rw [hf f (.head _)] at h
        simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at h
        exact go (fun g hg => hf g (.tail _ hg)) h
    exact go hno hs
  obtain ⟨eblk, hme, hsz, _, hperm, hkind, _, _⟩ := C99.Proof.allocChecked_new_block_contents halloc
  have hm1 : m1.blocks eBid = some eblk := C99.Proof.initGlobs_preserves_block hme hg
  rw [hosE, hm02, hstatEq]
  exact ⟨eblk, hm1, hkind, hperm, hsz⟩

end Libpsl.Proof.Psl
