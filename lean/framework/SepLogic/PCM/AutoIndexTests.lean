import SepLogic.PCM.AutoSegment
import C99.DSL

/-!
# Tests for `pcm_step_index`

Each function is proved by `pcm_enter` and `pcm_run`, for any program in
which the global tables are the blocks the hypotheses `(prog.fnStatics "f" ++ prog.globalEnv).lookup`
name.

- `raw_toupper`: a global `const unsigned char[256]` indexed by `(unsigned char)in`; the bound
  is the range of the conversion.
- `hexbyte`: a global `const char[]` indexed by `val >> 4` and `val & 0x0F` (an `int` after
  promotion: the index is not negative and below 16 by the shift and the mask), the bytes
  stored into `dest[0]`, `dest[1]` of a writable byte array.
- `get16bit`: `doh[index]` and `doh[index + 1]` from a byte array at any offset, the bound
  `index + 1 < length` being a precondition (the caller bounds the index).
- `name`: a table of pointers, `if (i < sizeof(names) / sizeof(names[0])) return names[i];`:
  `sizeof` of an expression, and the bound from the guard.
- `wget`: a global `const unsigned int[4]` indexed by `i & 3`.
- `setb`: `buf[i] = v` into a byte array, with `i < length` a precondition.
- `bset2`: `buf[i] = buf[i + 1]`, a read and a store in the same byte array.
- `wset`: `if (i < 4) t[i] = v;` into an array of `unsigned int` owned as
  `BlockInfo b bm ∗ ArrayAt …` (the bound from the guard; the paths join after the `if`).
- `get16_nobound`: without the precondition the step fails, naming the bound.
-/

set_option maxRecDepth 100000

namespace SepLogic.PCM.IndexTests

open C99

c_tu_begin idxTU "index_test.c"

c_global static const unsigned char touppermap[256] = {0};
c_global static const char digits[] = "0123456789ABCDEF";
c_global static const char * const names[] = { "zero", "one", "two" };
c_global static const unsigned int wtab[4] = { 1, 2, 3, 4 };

c_fn char raw_toupper(char in) {
  return (char)touppermap[(unsigned char)in];
}

c_fn void hexbyte(unsigned char * dest, unsigned char val) {
  dest[0] = digits[val >> 4];
  dest[1] = digits[val & 0x0F];
}

c_fn unsigned int get16bit(const unsigned char * doh, unsigned int index) {
  return ((doh[index] << 8) | doh[index + 1]);
}

c_fn const char * name(unsigned int i) {
  if (i < sizeof(names) / sizeof(names[0])) {
    return names[i];
  }
  return ((void *)0);
}

c_fn unsigned int wget(unsigned int i) {
  return wtab[i & 3];
}

c_fn void setb(unsigned char * buf, unsigned int i, unsigned char v) {
  buf[i] = v;
}

c_fn void bset2(unsigned char * buf, unsigned int i) {
  buf[i] = buf[i + 1];
}

c_fn void wset(unsigned int * t, unsigned int i, unsigned int v) {
  if (i < 4) {
    t[i] = v;
  }
}

c_tu_end idxTU

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-! ## `raw_toupper`: a global byte table -/

def specUpper (b0 : BlockId) : PCMFnSpec where
  paramTys := [.int .i8]
  retTy := .int .i8
  ghost := BitVec 8 × Frac × BlockMeta × List UInt8
  pre := fun g args => ⌜args = [.int .i8 g.1] ∧ g.2.2.2.length = 256⌝ ∗
    BlockInfo b0 g.2.2.1 ∗ BytesAt b0 0 g.2.1 g.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i8) rv⌝

theorem valid_raw_toupper {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b0 : BlockId}
    (hgv0 : (prog.fnStatics "raw_toupper" ++ prog.globalEnv).lookup "touppermap" =
      some (b0, .array (.const_ (.int .u8)) (some 256))) :
    PCMBodyValid prog cfg ext n "raw_toupper" idxTU_fn_raw_toupper (specUpper b0) := by
  pcm_enter
  rcases _g with ⟨c, q, bm, bs⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hlen⟩, _hSt⟩ := hS
  dsimp only at heq hlen _hSt
  injection heq with _ha0 _
  pcm_run

/-! ## `hexbyte`: a global `char` table, stores into a byte array -/

def specHex (b0 : BlockId) : PCMFnSpec where
  paramTys := [.ptr (.int .u8), .int .u8]
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × List UInt8 × BitVec 8 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.2.2.1] ∧ g.2.2.2.1.length = 2 ∧
      g.2.2.1.perm = .rw ∧ g.2.2.2.2.2.2.2.length = 17⌝ ∗
    BlockInfo g.1 g.2.2.1 ∗ BytesAt g.1 g.2.1 Frac.full g.2.2.2.1 ∗
    BlockInfo b0 g.2.2.2.2.2.2.1 ∗ BytesAt b0 0 g.2.2.2.2.2.1 g.2.2.2.2.2.2.2
  post := fun _ _ _ => ⌜True⌝

theorem valid_hexbyte {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b0 : BlockId}
    (hgv0 : (prog.fnStatics "hexbyte" ++ prog.globalEnv).lookup "digits" =
      some (b0, .array (.const_ (.int .i8)) (some 17))) :
    PCMBodyValid prog cfg ext n "hexbyte" idxTU_fn_hexbyte (specHex b0) := by
  pcm_enter
  rcases _g with ⟨b, o, bm, bs, val, q, dm, ds⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hlen, hrw, hdl⟩, _hSt⟩ := hS
  dsimp only at heq hlen hrw hdl _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  cases _ha1
  pcm_run

/-! ## `get16bit`: a byte array at any offset, the bound a precondition -/

def specGet16 : PCMFnSpec where
  paramTys := [.ptr (.const_ (.int .u8)), .int .u32]
  retTy := .int .u32
  ghost := BlockId × Nat × Frac × BlockMeta × List UInt8 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.2.2.2] ∧
      g.2.2.2.2.2.toNat + 1 < g.2.2.2.2.1.length⌝ ∗
    BlockInfo g.1 g.2.2.2.1 ∗ BytesAt g.1 g.2.1 g.2.2.1 g.2.2.2.2.1
  post := fun _ _ rv => ⌜PCMRetCanon (.int .u32) rv⌝

theorem valid_get16bit {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "get16bit" idxTU_fn_get16bit specGet16 := by
  pcm_enter
  rcases _g with ⟨b, o, q, bm, bs, ix⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hlen⟩, _hSt⟩ := hS
  dsimp only at heq hlen _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  cases _ha1
  pcm_run

/-! ## `name`: a table of pointers, `sizeof` of an expression -/

def specName (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := [.int .u32]
  retTy := .ptr (.const_ (.int .i8))
  ghost := BitVec 32 × Frac × List Val
  pre := fun g args => ⌜args = [.int .u32 g.1] ∧ g.2.2.length = 3⌝ ∗
    ArrayAt tags b0 0 g.2.1 (.ptr (.const_ (.int .i8))) g.2.2
  post := fun _ _ rv => ⌜PCMRetCanon (.ptr (.const_ (.int .i8))) rv⌝

theorem valid_name {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "name" ++ prog.globalEnv).lookup "names" =
      some (b0, .array (.const_ (.ptr (.const_ (.int .i8)))) (some 3))) :
    PCMBodyValid prog cfg ext n "name" idxTU_fn_name (specName prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨ix, q, vs⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hlen⟩, _hSt⟩ := hS
  dsimp only at heq hlen _hSt
  injection heq with _ha0 _
  cases _ha0
  pcm_run

/-! ## `wget`: a global table of `unsigned int` -/

def specW (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := [.int .u32]
  retTy := .int .u32
  ghost := BitVec 32 × Frac × List Val
  pre := fun g args => ⌜args = [.int .u32 g.1] ∧ g.2.2.length = 4⌝ ∗
    ArrayAt tags b0 0 g.2.1 (.int .u32) g.2.2
  post := fun _ _ rv => ⌜PCMRetCanon (.int .u32) rv⌝

theorem valid_wget {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "wget" ++ prog.globalEnv).lookup "wtab" =
      some (b0, .array (.const_ (.int .u32)) (some 4))) :
    PCMBodyValid prog cfg ext n "wget" idxTU_fn_wget (specW prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨ix, q, vs⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hlen⟩, _hSt⟩ := hS
  dsimp only at heq hlen _hSt
  injection heq with _ha0 _
  cases _ha0
  pcm_run

/-! ## `setb`: a store at a computed index -/

def specSetb : PCMFnSpec where
  paramTys := [.ptr (.int .u8), .int .u32, .int .u8]
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × List UInt8 × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.2.2.1, .int .u8 g.2.2.2.2.2] ∧
      g.2.2.2.2.1.toNat < g.2.2.2.1.length ∧ g.2.2.1.perm = .rw⌝ ∗
    BlockInfo g.1 g.2.2.1 ∗ BytesAt g.1 g.2.1 Frac.full g.2.2.2.1
  post := fun _ _ _ => ⌜True⌝

theorem valid_setb {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "setb" idxTU_fn_setb specSetb := by
  pcm_enter
  rcases _g with ⟨b, o, bm, bs, ix, v⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hlen, hrw⟩, _hSt⟩ := hS
  dsimp only at heq hlen hrw _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  cases _ha1
  cases _ha2
  pcm_run

/-! ## `bset2`: a read and a store in one byte array -/

def specBset2 : PCMFnSpec where
  paramTys := [.ptr (.int .u8), .int .u32]
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × List UInt8 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.2.2] ∧
      g.2.2.2.2.toNat + 1 < g.2.2.2.1.length ∧ g.2.2.1.perm = .rw⌝ ∗
    BlockInfo g.1 g.2.2.1 ∗ BytesAt g.1 g.2.1 Frac.full g.2.2.2.1
  post := fun _ _ _ => ⌜True⌝

theorem valid_bset2 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "bset2" idxTU_fn_bset2 specBset2 := by
  pcm_enter
  rcases _g with ⟨b, o, bm, bs, ix⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hlen, hrw⟩, _hSt⟩ := hS
  dsimp only at heq hlen hrw _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  cases _ha1
  pcm_run

/-! ## `wset`: a store into an array of `unsigned int` under a guard -/

def specWset (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.int .u32), .int .u32, .int .u32]
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × List Val × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.2.2.1, .int .u32 g.2.2.2.2.2] ∧
      g.2.2.2.1.length = 4 ∧ g.2.2.1.perm = .rw⌝ ∗
    BlockInfo g.1 g.2.2.1 ∗ ArrayAt tags g.1 g.2.1 Frac.full (.int .u32) g.2.2.2.1
  post := fun _ _ _ => ⌜True⌝

theorem valid_wset {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "wset" idxTU_fn_wset (specWset prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, bm, vs, ix, v⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hlen, hrw⟩, _hSt⟩ := hS
  dsimp only at heq hlen hrw _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  cases _ha1
  cases _ha2
  pcm_run

/-! ## An array member inside a larger block -/

private def byteMember : Option PtrOrigin := some ⟨0, 2, [(0, some "bytes")]⟩

/-- The stepper preserves the member's origin when it computes the address of its second byte. -/
theorem valid_member_index {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n b : Nat}
    {bm : BlockMeta} {q : Frac} {bs : List UInt8} {R : PProp} {F : Heaplet} {m : Mem}
    {ctx : ExprCtx} {env : Env} {blks : List BlockId} {os : OSState} {kc : Cont} {mods : ModSet}
    {fs : List ExprFrame} {Φ : Val → Mem → OSState → Prop}
    (_hSt : PCMSt m ((BlockInfo b bm ∗ BytesAt b 0 q bs) ∗ R) F) (hi : 1 < bs.length)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b 1 (.int .u8) byteMember) fs) ctx mods) env blks m os kc) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u32 1) (.int .u32))
        (.indexIdxF .lval (.ptr b 0 byteMember) (.ptr (.int .u8)) (.elements 2) :: fs)) ctx mods)
        env blks m os kc) Φ := by
  pcm_step_index
  exact hk

/-- A block may contain a neighbor at offset 2; neither the declared array nor the saved
member pointer permits reading that byte. -/
theorem member_index_rejects_neighbor (cfg : PointerConfig) (tags : TypeEnv) (m : Mem) (b : BlockId) :
    evalSubscript cfg tags m (.ptr b 0 byteMember) (.int .u8) 2 (.elements 2) false = none ∧
    readSelection tags m [] .rval [] b 2 (.int .u8) byteMember none = none := by
  refine ⟨rfl, ?_⟩
  have hsz : sizeofTy tags (.int .u8) = 1 := sizeofTy_scalar tags (sk := .int .u8) rfl
  unfold readSelection selectionOrigin
  simp only [subscriptAddress, Bool.false_eq_true, ↓reduceIte, hsz]
  rfl

/-! ## Without the bound -/

def specGet16Open : PCMFnSpec where
  paramTys := [.ptr (.const_ (.int .u8)), .int .u32]
  retTy := .int .u32
  ghost := BlockId × Nat × Frac × BlockMeta × List UInt8 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.2.2.2]⌝ ∗
    BlockInfo g.1 g.2.2.2.1 ∗ BytesAt g.1 g.2.1 g.2.2.1 g.2.2.2.2.1
  post := fun _ _ rv => ⌜PCMRetCanon (.int .u32) rv⌝

/-- error: pcm_step_index: cannot prove the index bound: _bv.toNat < bs.length -/
#guard_msgs (error, drop info) in
example {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "get16bit" idxTU_fn_get16bit specGet16Open := by
  pcm_enter
  rcases _g with ⟨b, o, q, bm, bs, ix⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  cases _ha1
  pcm_run
  pcm_step_index

/-- info: 'SepLogic.PCM.IndexTests.valid_raw_toupper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_raw_toupper

/-- info: 'SepLogic.PCM.IndexTests.valid_hexbyte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_hexbyte

/-- info: 'SepLogic.PCM.IndexTests.valid_get16bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_get16bit

/-- info: 'SepLogic.PCM.IndexTests.valid_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_name

/-- info: 'SepLogic.PCM.IndexTests.valid_wget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_wget

/-- info: 'SepLogic.PCM.IndexTests.valid_setb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_setb

/-- info: 'SepLogic.PCM.IndexTests.valid_bset2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_bset2

/-- info: 'SepLogic.PCM.IndexTests.valid_wset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_wset

end SepLogic.PCM.IndexTests
