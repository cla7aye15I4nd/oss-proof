import Nghttp3.Code.lib.«nghttp3_http.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp3_http.c`: `check_authority`, `check_path`, `check_token`

Each function walks `value[0 .. len)` with `for (last = value + len; value != last; ++value)`
and returns 0 at the first byte whose entry in a global `int8_t[256]` table is zero
(`VALID_AUTHORITY_CHARS`, `VALID_PATH_CHARS`, `VALID_TOKEN_CHARS`), else 1; `check_token`
first returns 0 for `len == 0`. The bodies are proved in `SepLogic.PCM`:

- `value` points at any offset `o` of any block `b` and owns `len` readable bytes (`BytesAt`,
  any fraction, any contents; `len` is any `size_t`, zero included) with the block's `BlockInfo`.
- The table is the block `bt` the hypothesis on `prog.fnStatics ++ prog.globalEnv` names, owned
  as `BlockInfo` and `BytesAt` at offset 0 with 256 bytes (any fraction, any contents).
- `cfg.allowAddZeroAny`, the configuration under which `p + 0` is defined for any pointer (a
  benign C2y idiom): it is used only for `value + len` with `len = 0`, where the buffer owns
  no byte that would show the block to be live.
- The footprint is handed back unchanged and the result is a canonical `int`.

The loop is proved with `WP.forCond_inv` (the loop rule with the function's own frame). The
invariant `I k`: `k ≤ len`, `last` holds `b + (o + len)`, `value` holds `b + (o + k)`, `len`,
the buffer and the table unchanged. `pcm_run` runs the code before the loop, the guard (both
paths, the `return 0` path included) and the index `T[*value]` into the table; by hand are
`value + len` (`WP.ptr_add_u64`), the read `*value` inside the owned bytes
(`WP.deref_read_bytesAt_u8`) and `++value` (`WP.incDec_ptr_byte`).

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's goal.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Nghttp3.Proof.CheckAuthority

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Nghttp3.Lib.Http

structure Ghost where
  b : BlockId
  o : Nat
  q : Frac
  bm : BlockMeta
  bs : List UInt8
  bt : BlockId
  qt : Frac
  bmt : BlockMeta
  tbl : List UInt8
  nv : BitVec 64

def spec (fn : FnDef) (bt : BlockId) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := Ghost
  pre := fun g args =>
    ⌜args = [.ptr g.b (Int64.ofInt (g.o : Int)), .int .u64 g.nv] ∧ g.bs.length = g.nv.toNat ∧
      g.tbl.length = 256 ∧ g.bt = bt⌝ ∗
    BlockInfo g.b g.bm ∗ BytesAt g.b g.o g.q g.bs ∗
    BlockInfo bt g.bmt ∗ BytesAt bt 0 g.qt g.tbl
  post := fun g _ rv =>
    ⌜PCMRetCanon fn.retTy rv⌝ ∗
    BlockInfo g.b g.bm ∗ BytesAt g.b g.o g.q g.bs ∗
    BlockInfo bt g.bmt ∗ BytesAt bt 0 g.qt g.tbl

set_option hygiene false in
/-- The body proof of `for (last = value + len; value != last; ++value) if (!T[*value]) return 0;`
over a byte buffer and a global `int8_t[256]` table `T`. -/
macro "check_chars_proof" ids:Lean.binderIdent* : tactic => `(tactic| (
    pcm_enter
    rcases _g with ⟨b, o, q, bm, bs, bt', qt, bmt, tbl, nv⟩
    have hS := _hSt.elim_pure_sep_right
    clear _hSt
    obtain ⟨⟨heq, hla, hlt, hbt⟩, _hSt⟩ := hS
    dsimp only at heq hla hlt hbt _hSt hk
    injection heq with _ha0 heq
    injection heq with _ha1 _
    subst _ha0 hbt
    injection _ha1 with _ h2
    subst h2
    pcm_run
    have hsz : sizeofTy prog.tags
        (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_ = 1 := by
      rw [sizeofTy_scalar prog.tags (sk := .int .u8) rfl]; rfl
    refine WP.ptr_add_u64 (b := b) (o := o) (bm := bm)
      (el := (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_)
      rfl hsz ?_ (fun _ => hz) ?_ ?_
    · intro hp
      exact PCMSt.bytesAt_live (by omega) (_hSt.conseq
        ((by pcm_frame : _ ⊢ (BlockInfo b bm ∗ BytesAt b o q bs) ∗ _).trans (psep_assoc _ _ _).mp))
    · intro hp
      have := PCMSt.bytesAt_bound (by omega) (_hSt.conseq
        ((by pcm_frame : _ ⊢ (BlockInfo b bm ∗ BytesAt b o q bs) ∗ _).trans (psep_assoc _ _ _).mp))
      omega
    pcm_run
    rename_i $ids*
    let I : Nat → PProp := fun k =>
      ⌜k ≤ _bv.toNat⌝ ∗
      (StackSlot prog.tags _bid (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
          (Val.ptr b (Int64.ofInt ↑(o + _bv.toNat))) ∗
        StackSlot prog.tags vS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
            (Val.ptr b (Int64.ofInt ↑(o + k))) ∗
          StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64)) (Val.int IntKind.u64 _bv) ∗
            BlockInfo b bm ∗ BytesAt b o q bs ∗ BlockInfo bt' bmt ∗ BytesAt bt' 0 qt tbl)
    refine WP.forCond_inv I (a0 := 0) (F := _F) ?_ ?_ ?_
    · refine _hSt.conseq ?_
      exact psep_pure_intro_left (Nat.zero_le _) (by simp only [Nat.add_zero]; exact Entails.refl _)
    · intro a mL osL hIa
      exact ⟨_, rfl⟩
    · intro j hj hIH a mL osL hIa s1 hd
      replace hk := fun rv m' os' h t => WP.le hj (hk rv m' os' h t)
      obtain ⟨hka, _hSt⟩ := hIa.elim_pure_left
      dsimp only [stepDet, stepExprPure] at hd
      injection hd with hEq; injection hEq with hEq; subst hEq
      dsimp only
      pcm_run
      have hlv : a < _bv.toNat := by
        have : o + a ≠ o + _bv.toNat := by
          intro h; apply _hpq; rw [show a = _bv.toNat by omega]
        omega
      have hlt' : a < bs.length := by
        have hla' : bs.length = _bv.toNat := hla
        omega
      refine WP.deref_read_bytesAt_u8 (b := b) (o := o) (i := a) (bm := bm) (q := q) (bs := bs)
        (el := (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_)
        rfl rfl hlt' (by pcm_nomods) (_hSt.conseq ((by pcm_frame :
          _ ⊢ (BlockInfo b bm ∗ BytesAt b o q bs) ∗ _).trans (psep_assoc _ _ _).mp)) ?_
      pcm_run
      dsimp only [loopNext]
      pcm_run
      have hbA := PCMSt.bytesAt_bound (by omega) (_hSt.conseq
        ((by pcm_frame : _ ⊢ (BlockInfo b bm ∗ BytesAt b o q bs) ∗ _).trans (psep_assoc _ _ _).mp))
      have hlA := PCMSt.bytesAt_live (by omega) (_hSt.conseq
        ((by pcm_frame : _ ⊢ (BlockInfo b bm ∗ BytesAt b o q bs) ∗ _).trans (psep_assoc _ _ _).mp))
      refine WP.incDec_ptr_byte (b := b) (o := o + a) (bm := bm) (Or.inl rfl) rfl rfl hsz
        ?_ (by omega) hlA (by pcm_get_st) ?_
      · simp [C99.ModSet.conflicts]
      intro m1 _hSt
      pcm_run
      refine hIH (a + 1) _ _ (_hSt.conseq ?_)
      exact psep_pure_intro_left (by omega) (by pcm_cancel)
))

theorem check_authority_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {bt : BlockId} (hz : cfg.allowAddZeroAny = true)
    (hgv : (prog.fnStatics "check_authority" ++ prog.globalEnv).lookup "VALID_AUTHORITY_CHARS" =
      some (bt, .array (.const_ (.int .i8)) (some 256))) :
    PCMBodyValid prog cfg ext n "check_authority" httpTU_fn_check_authority (spec httpTU_fn_check_authority bt) := by
  check_chars_proof vS _ _ _ _ _

/--
info: 'Nghttp3.Proof.CheckAuthority.check_authority_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms check_authority_body

theorem check_path_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {bt : BlockId} (hz : cfg.allowAddZeroAny = true)
    (hgv : (prog.fnStatics "check_path" ++ prog.globalEnv).lookup "VALID_PATH_CHARS" =
      some (bt, .array (.const_ (.int .i8)) (some 256))) :
    PCMBodyValid prog cfg ext n "check_path" httpTU_fn_check_path (spec httpTU_fn_check_path bt) := by
  check_chars_proof vS _ _ _ _ _

/--
info: 'Nghttp3.Proof.CheckAuthority.check_path_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms check_path_body

theorem check_token_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {bt : BlockId} (hz : cfg.allowAddZeroAny = true)
    (hgv : (prog.fnStatics "check_token" ++ prog.globalEnv).lookup "VALID_TOKEN_CHARS" =
      some (bt, .array (.const_ (.int .i8)) (some 256))) :
    PCMBodyValid prog cfg ext n "check_token" httpTU_fn_check_token (spec httpTU_fn_check_token bt) := by
  check_chars_proof vS _ _ _ _ _ _

/--
info: 'Nghttp3.Proof.CheckAuthority.check_token_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms check_token_body

end Nghttp3.Proof.CheckAuthority
