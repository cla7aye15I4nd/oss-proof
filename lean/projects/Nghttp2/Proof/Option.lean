import Nghttp2.Proof.Callbacks

/-!
# Proof of `nghttp2_option.c` (All 21 Public APIs)

Verifies safety, termination, and Verus-style postconditions for every public function in
`nghttp2_option.c`:
1. `nghttp2_option_new` (via `Callbacks.alloc_out_call_ok`)
2. `nghttp2_option_del` (via `Callbacks.free_del_call_ok`)
3. All 15 single-field setters (`option->opt_set_mask |= K; option->fld = val;`) via one
   generic `SepLogic.PCM` theorem `opt_set1_call_ok` (2 disjoint slices: `PointsToRW` on
   `opt_set_mask` + `PointsToAny` on target field)
4. Both 2-field rate-limit setters (`stream_reset_rate_limit`, `glitch_rate_limit`) via one
   generic `SepLogic.PCM` theorem `opt_set2_call_ok` (3 disjoint slices)
5. `nghttp2_option_set_builtin_recv_extension_type` (`switch (type)` with 3 active cases +
   no-op default branch)
6. `nghttp2_option_set_user_recv_extension_type` + static helper `set_ext_type` (early
   return for `type < 10`, else `opt_set_mask |= 32U` + byte-granular `user_recv_ext_types`)
-/

set_option maxRecDepth 20000

namespace Nghttp2.Proof.Option

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Nghttp2 Nghttp2.Spec Nghttp2.Lib.Option
open Nghttp2.Proof Nghttp2.Proof.PCM Nghttp2.Proof.LoopFreeTerm Nghttp2.Proof.Callbacks

/-! ## 1. `struct nghttp2_option` Layout & Shared Statement Helpers -/

private abbrev optTy : CTy := .typedef "nghttp2_option" (.structTy "nghttp2_option")
private abbrev u8Ty : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev u32Ty : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
private abbrev u64Ty : CTy := .typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))

private abbrev optFields : List (String × CTy) :=
  match optionTU.items.find? (fun | .tagDecl false (some "nghttp2_option") _ _ _ => true | _ => false) with
  | some (.tagDecl false (some "nghttp2_option") _ fs _) => fs
  | _ => []

private theorem opt_fields_lookup :
    baseProg.tags.lookup "nghttp2_option" = some (.structDef optFields 1) := rfl

private theorem opt_size : sizeofTy baseProg.tags (.structTy "nghttp2_option") = 160 :=
  (sizeofTy_struct_eq_fast opt_fields_lookup rfl).trans (by decide +kernel)

private theorem opt_size_typedef : sizeofTy baseProg.tags optTy = 160 := by
  unfold optTy sizeofTy; rw [sizeofAux]; exact opt_size

private theorem opt_align : alignofTy baseProg.tags (.structTy "nghttp2_option") = 8 :=
  (alignofTy_struct_eq_fast opt_fields_lookup rfl).trans (by decide +kernel)

private theorem opt_fieldLayout_eq (fld : String) :
    fieldLayout? linked.tags (.structTy "nghttp2_option") fld =
      findStructFieldFast 0 fld optFields :=
  fieldLayout_struct_eq_fast opt_fields_lookup rfl fld

/-- Structurally-recursive field lookup returning `(byteOffset, fieldIndex)` (`Option (Nat × Nat)`
has `DecidableEq`, so `decide +kernel` evaluates instantaneously without unary `whnf` depth limits). -/
def findStructFieldIdx (bo idx : Nat) (target : String) : List (String × CTy) → Option (Nat × Nat)
  | [] => none
  | (fname, fty) :: rest =>
    let fsz := tagFreeSize fty
    let fa := max 1 (tagFreeAlign fty)
    let start := memberBit bo (if fty.bitWidth?.isSome then fa else fsz) fa fty.bitWidth?
    if fname == target then some (start / 8, idx)
    else findStructFieldIdx (start + fty.bitWidth?.getD (8 * fsz)) (idx + 1) target rest

theorem findStructFieldFast_of_idx {bo idx : Nat} {target : String} {fs : List (String × CTy)}
    {foff fidx : Nat} {fty : CTy}
    (hidx : findStructFieldIdx bo idx target fs = some (foff, fidx))
    (hget : fs[fidx - idx]? = some (target, fty))
    (hnb : fty.bitWidth? = none) :
    findStructFieldFast bo target fs = some (foff, fty) := by
  induction fs generalizing bo idx with
  | nil => simp [findStructFieldIdx] at hidx
  | cons hd tl ih =>
    rcases hd with ⟨fname, ft⟩
    unfold findStructFieldIdx at hidx
    unfold findStructFieldFast
    dsimp only at hidx ⊢
    by_cases hfn : (fname == target) = true
    · simp only [hfn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hidx ⊢
      obtain ⟨rfl, rfl⟩ := hidx
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      obtain ⟨_, heqT⟩ := hget
      subst heqT
      cases ft <;> simp [CTy.bitWidth?] at hnb ⊢
    · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hidx ⊢
      have hge : idx + 1 ≤ fidx := by
        have hgo : ∀ (b0 i0 : Nat) (l : List (String × CTy)),
            findStructFieldIdx b0 i0 target l = some (foff, fidx) → i0 ≤ fidx := by
          intro b0 i0 l
          induction l generalizing b0 i0 with
          | nil => intro h; cases h
          | cons p ps ihp =>
            intro h; unfold findStructFieldIdx at h; dsimp only at h
            split at h
            · injection h with h; injection h with _ h; omega
            · have := ihp _ _ h; omega
        exact hgo _ _ tl hidx
      have hget' : tl[fidx - (idx + 1)]? = some (target, fty) := by
        have heq : fidx - idx = (fidx - (idx + 1)) + 1 := by omega
        rw [heq] at hget; simpa using hget
      exact ih hidx hget'

private theorem opt_fl_of_idx {fld : String} {foff fidx : Nat} {fty : CTy}
    (hidx : findStructFieldIdx 0 0 fld optFields = some (foff, fidx))
    (hget : optFields[fidx]? = some (fld, fty))
    (hnb : fty.bitWidth? = none) :
    fieldLayout? linked.tags (.structTy "nghttp2_option") fld = some (foff, fty) :=
  (opt_fieldLayout_eq fld).trans (findStructFieldFast_of_idx hidx (by simpa using hget) hnb)

private theorem opt_mask_fl :
    fieldLayout? linked.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, u32Ty) :=
  opt_fl_of_idx (fidx := 10) (by decide +kernel) rfl rfl

private theorem opt_builtin_fl :
    fieldLayout? linked.tags (.structTy "nghttp2_option") "builtin_recv_ext_types" = some (92, u32Ty) :=
  opt_fl_of_idx (fidx := 13) (by decide +kernel) rfl rfl

private theorem opt_user_ext_fl :
    fieldLayout? linked.tags (.structTy "nghttp2_option") "user_recv_ext_types" =
      some (124, .array u8Ty (some 32)) :=
  opt_fl_of_idx (fidx := 21) (by decide +kernel) rfl rfl

private theorem int64_bmod_add_nat {o foff : Nat} (hlim : o + foff < ptrDiffLimit) :
    Int64.ofInt ((o : Int).bmod Int64.size) + Int64.ofInt (foff : Int) =
      Int64.ofInt ((o + foff : Nat) : Int) := by
  have hsz64 : (Int64.size : Int) = 18446744073709551616 := rfl
  have hoLt : (o : Int) < 9223372036854775808 := by rw [ptrDiffLimit_val] at hlim; omega
  have ho : (o : Int).bmod Int64.size = (o : Int) :=
    Int.bmod_eq_of_le (by rw [hsz64]; omega) (by rw [hsz64]; omega)
  rw [ho]
  exact congrArg (fun bv => Int64.ofUInt64 ⟨bv⟩) (by
    change BitVec.ofInt 64 (o : Int) + BitVec.ofInt 64 (foff : Int) = _
    rw [← BitVec.ofInt_add]; congr 1)

private theorem unpack_opt_u32 {m : Mem} {b : BlockId} {off : Int64} {fld : String} {fo : Nat}
    (hlo : 0 ≤ off.toInt)
    (hfl : fieldLayout? linked.tags (.structTy "nghttp2_option") fld = some (fo, u32Ty))
    (hinit : FieldInit linked.tags m (.ptr b off) "nghttp2_option" fld) :
    ∃ prev : BitVec 32,
      Sem.readVal linked.tags m b (Int64.ofInt ((off.toInt.toNat + fo : Nat) : Int)) u32Ty =
        some (.int .u32 prev) := by
  unfold FieldInit readField? at hinit
  dsimp only at hinit
  rw [hfl] at hinit
  dsimp only [Bind.bind, Option.bind] at hinit
  cases hrd : Sem.readVal linked.tags m b (Int64.ofInt (off.toInt + fo)) u32Ty with
  | none => rw [hrd] at hinit; simp at hinit
  | some v =>
    rw [int64_add_nat_eq hlo] at hrd
    obtain ⟨_, _, _, _, _, _, _, henc⟩ := readVal_to_raw (sk := .int .u32) rfl hrd
    unfold encodeTyped? at henc; simp only [scalarKind?, CTy.unqual, Option.bind_some] at henc
    cases v with
    | «int» k' bv' =>
      unfold encodeScalar? at henc
      dsimp only at henc
      split at henc
      · next heq => cases heq; exact ⟨bv', hrd⟩
      · cases henc
    | _ => simp [encodeScalar?] at henc

private theorem raw_pointsToRW_of_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {o : Nat} {ty : CTy} {v : Val} {sk : ScalarKind}
    (hsk : scalarKind? ty = some sk)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hlim : o < ptrDiffLimit)
    (hal : (blk.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hhi : o + sizeofTy tags ty ≤ blk.size)
    (hrd : Sem.readVal tags m b (Int64.ofInt (o : Int)) ty = some v) :
    BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o (sizeofTy tags ty)) ⊢
      PointsToRW tags b o ty v := by
  obtain ⟨blk', bs, hb', _, _, _, hrb, henc⟩ := readVal_to_raw hsk hrd
  rw [hb, Option.some.injEq] at hb'; subst blk'
  have hlen : bs.length = sizeofTy tags ty := (encodeTyped?_length tags henc).1
  have hbsEq : bs = blkSlice blk o (sizeofTy tags ty) := by
    have h1 := blkSlice_eq_of_readBytes hb hrb
    rwa [int64_ofNat_toInt hlim, Int.toNat_natCast, hlen] at h1
  rw [← hbsEq]
  exact pointsToRW_of_raw_slice hrw hal (by rw [hlen]; exact hhi) henc

private theorem applyBinary_bitOr_u32 (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (prev : BitVec 32) {mask : Nat} (hmask : mask < 2 ^ 32) :
    applyBinary cfg tags m .bitOr (.int .u32 prev) u32Ty
      (.int .u32 (BitVec.ofNat 32 mask)) (.int .u32) =
      some (.int .u32 (prev ||| BitVec.ofNat 32 mask), .int .u32) := by
  change some (Val.int .u32 (BitVec.ofInt 32 (prev.toNat : Int) ||| BitVec.ofInt 32 ((BitVec.ofNat 32 mask).toNat : Int)), CTy.int .u32) = _
  congr 2; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt prev.isLt, Nat.mod_eq_of_lt hmask, Nat.mod_eq_of_lt hmask]

/-- Execute `option->fld |= maskU;` on a `PointsToRW` `uint32_t` field inside `WP`. -/
private theorem wp_opt_orEq_u32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    {bOpt b : BlockId} {o foff mask : Nat} {fld : String} {prev : BitVec 32}
    {R : PProp} {F : Heaplet}
    (hlook : env.lookup "option" = some (bOpt, .ptr optTy))
    (hfl : fieldLayout? prog.tags (.structTy "nghttp2_option") fld = some (foff, u32Ty))
    (hlim : o + foff < ptrDiffLimit)
    (hmask : mask < 2 ^ 32)
    (hSt : PCMSt m (StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsToRW prog.tags b (o + foff) u32Ty (.int .u32 prev) ∗ R) F)
    (hk : ∀ m',
      PCMSt m' (StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsToRW prog.tags b (o + foff) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.expr (.assign .orEq (.arrow (.var "option") fld)
      (.lit mask .u32 .U .dec none)))) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags optTy fld = some (foff, u32Ty) := by
    simpa [fieldLayout?, CTy.unqual, optTy] using hfl
  have hreadOpt := PCMSt.read_stackSlot rfl hSt
  have hreadFld := PCMSt.readPointsToRW rfl (hSt.conseq (by pcm_cancel :
    StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsToRW prog.tags b (o + foff) u32Ty (.int .u32 prev) ∗ R ⊢
    PointsToRW prog.tags b (o + foff) u32Ty (.int .u32 prev) ∗
      (StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗ R)))
  let nv : Val := .int .u32 (prev ||| BitVec.ofNat 32 mask)
  have henc : encodeTyped? u32Ty nv = some (Mem.encodeInt .u32 (prev ||| BitVec.ofNat 32 mask)) := rfl
  obtain ⟨m', hwr', hSt'⟩ := PCMSt.writePointsToRW (hSt.conseq (by pcm_cancel :
    StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsToRW prog.tags b (o + foff) u32Ty (.int .u32 prev) ∗ R ⊢
    PointsToRW prog.tags b (o + foff) u32Ty (.int .u32 prev) ∗
      (StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗ R))) rfl rfl henc
  have hcast : castVal m u32Ty nv = some nv := castVal_int_self m u32Ty .u32 rfl _
  have hwpPlace : writePlace prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) u32Ty (.rval nv u32Ty) =
      some (.rval nv u32Ty, m') :=
    writePlace_rval (by simp only [u32Ty, CTy.unqual, hcast]) hwr'
  have haddOff := int64_bmod_add_nat hlim
  have hbin := applyBinary_bitOr_u32 cfg prog.tags m prev hmask
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlook, hreadOpt, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [CTy.decay, CTy.unqual, hfl']; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hstep : stepExprPure prog cfg env m []
      (.ret (.rval (.int .u32 (BitVec.ofInt 32 (mask : Int))) (.int .u32))
        [.assignRhsF .orEq b (Int64.ofInt ((o : Int).bmod Int64.size) + Int64.ofInt (foff : Int)) u32Ty]) =
      some (.ret (.rval nv u32Ty) [], m', [⟨b, Int64.ofInt ((o + foff : Nat) : Int), sizeofTy prog.tags u32Ty⟩]) := by
    rw [haddOff]
    have hbv : BitVec.ofInt 32 (mask : Int) = BitVec.ofNat 32 mask := BitVec.ofInt_natCast 32 mask
    rw [hbv]
    simp only [stepExprPure, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
      bind, Option.bind_some, assignOpToBin?, hreadFld, hbin, pure, Pure.pure]
    dsimp only [nv] at hwpPlace ⊢
    rw [hwpPlace]; rfl
  refine WP.of_exprPure hstep ?_
  refine WP.of_det rfl ?_
  exact hk m' (hSt'.conseq (by pcm_cancel))

/-- Execute `option->fld = pVar;` on a `PointsToAny` scalar integer field inside `WP`. -/
private theorem wp_opt_assign_int {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    {bOpt bVal b : BlockId} {o foff : Nat} {fld pVar : String} {fty : CTy} {ik : IntKind}
    {bv : BitVec ik.bits} {R : PProp} {F : Heaplet}
    (hlookOpt : env.lookup "option" = some (bOpt, .ptr optTy))
    (hlookVal : env.lookup pVar = some (bVal, fty))
    (hunq : fty.unqual = .int ik) (hnc : fty.isConst = false)
    (hfl : fieldLayout? prog.tags (.structTy "nghttp2_option") fld = some (foff, fty))
    (hlim : o + foff < ptrDiffLimit)
    (hSt : PCMSt m (StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags bVal fty (.int ik bv) ∗
      PointsToAny prog.tags b (o + foff) fty ∗ R) F)
    (hk : ∀ m',
      PCMSt m' (StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        StackSlot prog.tags bVal fty (.int ik bv) ∗
        PointsToRW prog.tags b (o + foff) fty (.int ik bv) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.expr (.assign .eq (.arrow (.var "option") fld) (.var pVar))))
      env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags optTy fld = some (foff, fty) := by
    simpa [fieldLayout?, CTy.unqual, optTy] using hfl
  have hreadOpt := PCMSt.read_stackSlot rfl hSt
  have hreadVal := PCMSt.read_stackSlot rfl (hSt.conseq (by pcm_cancel :
    StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags bVal fty (.int ik bv) ∗
      PointsToAny prog.tags b (o + foff) fty ∗ R ⊢
    StackSlot prog.tags bVal fty (.int ik bv) ∗
      (StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToAny prog.tags b (o + foff) fty ∗ R)))
  have hsk : scalarKind? fty = some (.int ik) := by simp [scalarKind?, hunq]
  have henc : encodeTyped? fty (.int ik bv) = some (Mem.encodeInt ik bv) := by
    simp [encodeTyped?, hsk, encodeScalar?]
  obtain ⟨m', hwr', hSt'⟩ := PCMSt.writePointsToAny (hSt.conseq (by pcm_cancel :
    StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags bVal fty (.int ik bv) ∗
      PointsToAny prog.tags b (o + foff) fty ∗ R ⊢
    PointsToAny prog.tags b (o + foff) fty ∗
      (StackSlot prog.tags bOpt (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       StackSlot prog.tags bVal fty (.int ik bv) ∗ R))) rfl hnc henc
  have hcast := castVal_int_self m fty ik hunq bv
  have hwpPlace : writePlace prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty
      (.rval (.int ik bv) fty.decay) = some (.rval (.int ik bv) fty, m') :=
    writePlace_rval (by simp only [hunq, hcast]) hwr'
  have haddOff := int64_bmod_add_nat hlim
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookOpt, hreadOpt, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [CTy.decay, CTy.unqual, hfl']; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookVal, hunq, hreadVal, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_exprPure (by rw [haddOff]; exact stepExprPure_assignEq hwpPlace) ?_
  refine WP.of_det rfl ?_
  exact hk m' (hSt'.conseq (by pcm_cancel))

/-! ## 2. Generic `SepLogic.PCM` Proof for All 15 Single-Field Option Setters -/

private def optSet1Spec (tags : TypeEnv) (fty : CTy) (ik : IntKind) (foff mask : Nat) : PCMFnSpec where
  paramTys := [.ptr optTy, fty]
  retTy := .void
  ghost := BlockId × Nat × BitVec 32 × BitVec ik.bits
  pre := fun g args =>
    let (b, o, prev, bv) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int ik bv] ∧
      o + 80 < ptrDiffLimit ∧ o + foff < ptrDiffLimit⌝ ∗
    PointsToRW tags b (o + 80) u32Ty (.int .u32 prev) ∗
    PointsToAny tags b (o + foff) fty
  post := fun g _ rv =>
    let (b, o, prev, bv) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
    PointsToRW tags b (o + foff) fty (.int ik bv)

private theorem opt_set1_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fnName fld : String} {fty : CTy} {ik : IntKind} {foff mask : Nat}
    (hunq : fty.unqual = .int ik) (hnc : fty.isConst = false)
    (hmask : mask < 2 ^ 32)
    (hflMask : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, u32Ty))
    (hflFld : fieldLayout? prog.tags (.structTy "nghttp2_option") fld = some (foff, fty)) :
    PCMBodyValid prog cfg ext n fnName {
      name := fnName, retTy := .void,
      params := [{ name := "option", ty := .ptr optTy }, { name := "val", ty := fty }],
      variadic := false,
      body := .block [
        .expr (.assign .orEq (.arrow (.var "option") "opt_set_mask") (.lit mask .u32 .U .dec none)),
        .expr (.assign .eq (.arrow (.var "option") fld) (.var "val"))
      ]
    } (optSet1Spec prog.tags fty ik foff mask) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "option", ty := .ptr optTy }, { name := "val", ty := fty }]
    .void (.block [
      .expr (.assign .orEq (.arrow (.var "option") "opt_set_mask") (.lit mask .u32 .U .dec none)),
      .expr (.assign .eq (.arrow (.var "option") fld) (.var "val"))
    ])
    (optSet1Spec prog.tags fty ik foff mask).pre (optSet1Spec prog.tags fty ik foff mask).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, optTy, hunq]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨b, o, prev, bv⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    ParamSlots, optSet1Spec] at hSt ⊢
  obtain ⟨⟨hargs, hlimM, hlimF⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  subst a1; subst a2
  have hlookOpt : (("val", b2, fty) :: ("option", b1, .ptr optTy) :: (prog.fnStatics fnName ++ prog.globalEnv)).lookup "option" =
      some (b1, .ptr optTy) := by simp [List.lookup]
  have hlookVal : (("val", b2, fty) :: ("option", b1, .ptr optTy) :: (prog.fnStatics fnName ++ prog.globalEnv)).lookup "val" =
      some (b2, fty) := by simp [List.lookup]
  refine WP.of_det rfl ?_
  refine wp_opt_orEq_u32 hlookOpt hflMask hlimM hmask (hSt.conseq (by pcm_cancel :
    (StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (StackSlot prog.tags b2 fty (.int ik bv) ∗ pemp)) ∗
      PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 prev) ∗
      PointsToAny prog.tags b (o + foff) fty ⊢
    StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 prev) ∗
      (StackSlot prog.tags b2 fty (.int ik bv) ∗ PointsToAny prog.tags b (o + foff) fty))) (fun m2 hSt2 => ?_)
  refine WP.of_det rfl ?_
  refine wp_opt_assign_int hlookOpt hlookVal hunq hnc hflFld hlimF (hSt2.conseq (by pcm_cancel :
    StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
      (StackSlot prog.tags b2 fty (.int ik bv) ∗ PointsToAny prog.tags b (o + foff) fty) ⊢
    StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags b2 fty (.int ik bv) ∗
      PointsToAny prog.tags b (o + foff) fty ∗
      PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)))) (fun m3 hSt3 => ?_)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m3]
  have hsFree : PCMSt m3 (StackSlot prog.tags b2 fty (.int ik bv) ∗
      StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜Val.void = .void⌝ ∗
        PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
        PointsToRW prog.tags b (o + foff) fty (.int ik bv))) F := by
    refine hSt3.conseq ?_
    refine (by pcm_cancel :
      StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        StackSlot prog.tags b2 fty (.int ik bv) ∗
        PointsToRW prog.tags b (o + foff) fty (.int ik bv) ∗
        PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ⊢
      StackSlot prog.tags b2 fty (.int ik bv) ∗
        StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
         PointsToRW prog.tags b (o + foff) fty (.int ik bv))).trans ?_
    exact psep_mono_right (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
  have hsPost : PCMSt (m3.freeStack [b2, b1])
      (⌜Val.void = .void⌝ ∗
        PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
        PointsToRW prog.tags b (o + foff) fty (.int ik bv)) F := by
    refine PCMSt.freeStack_step_slot hsFree (fun h1 => ?_)
    refine PCMSt.freeStack_step_slot h1 (fun h2 => ?_)
    exact PCMSt.freeStack_empty h2
  refine WP.of_det rfl ?_
  exact hk .void (m3.freeStack [b2, b1]) os hsPost trivial

/-- Generic `Goal.safety` proof discharging ALL 15 single-field `nghttp2_option_set_*` APIs! -/
private theorem opt_set1_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {fnName fld : String} {fty : CTy} {ik : IntKind} {foff fsz fal mask : Nat}
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {optV : Val} {bv : BitVec ik.bits}
    (hfn : linked.fns fnName = some {
      name := fnName, retTy := .void,
      params := [{ name := "option", ty := .ptr optTy }, { name := "val", ty := fty }],
      variadic := false,
      body := .block [
        .expr (.assign .orEq (.arrow (.var "option") "opt_set_mask") (.lit mask .u32 .U .dec none)),
        .expr (.assign .eq (.arrow (.var "option") fld) (.var "val"))
      ]
    })
    (hproto : linked.fnProtos fnName = some (.void, [.ptr optTy, fty], false))
    (hunq : fty.unqual = .int ik) (hnc : fty.isConst = false)
    (hfl : fieldLayout? linked.tags (.structTy "nghttp2_option") fld = some (foff, fty))
    (hfsz : ik.bytes = fsz) (hfal : ik.align = fal)
    (hfit : foff + fsz ≤ 160) (hdvd8 : fal ∣ 8) (hdvdO : fal ∣ foff)
    (hdisjSlices : 80 + 4 ≤ foff ∨ foff + fsz ≤ 80)
    (hmask : mask < 2 ^ 32)
    (hneVerB : (fnName == "nghttp2_version") = false)
    (hpre : StructCell prog.tags (LibGlobals os0.errnoBlk m0) m optV "nghttp2_option" ∧
            FieldInit prog.tags m optV "nghttp2_option" "opt_set_mask") :
    ∃ s, callState prog env m os fnName [optV, .int ik bv] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy .void rv ∧
        (match rv with
         | .void => OptSetPost prog.tags m m' optV mask fld (.int ik bv)
         | _ => False) ∧
        FramePreserved m m' (writes [optV]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  have hneVer : fnName ≠ "nghttp2_version" := fun h => by subst h; simp at hneVerB
  obtain ⟨⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩, hinitMask⟩ := hpre
  have hskF : scalarKind? fty = some (.int ik) := by simp [scalarKind?, hunq]
  have hszF : sizeofTy linked.tags fty = fsz := (sizeofTy_scalar linked.tags hskF).trans hfsz
  have halF : alignofTy linked.tags fty = fal := (alignofTy_scalar linked.tags hskF).trans hfal
  have hszM : sizeofTy linked.tags u32Ty = 4 := sizeofTy_scalar linked.tags (sk := .int .u32) rfl
  have halM : alignofTy linked.tags u32Ty = 4 := alignofTy_scalar linked.tags (sk := .int .u32) rfl
  obtain ⟨hlo, hhiM, hlimM, halM'⟩ := field_align_bounds_of_structCell hin hal opt_mask_fl
    (by rw [opt_size, hszM]; decide) (by rw [opt_align, halM]; decide) (by rw [halM]; decide)
  obtain ⟨_, hhiF, hlimF, halF'⟩ := field_align_bounds_of_structCell hin hal hfl
    (by rw [opt_size, hszF]; exact hfit) (by rw [opt_align, halF]; exact hdvd8) (by rw [halF]; exact hdvdO)
  obtain ⟨prev, hprevRead⟩ := unpack_opt_u32 hlo opt_mask_fl hinitMask
  let o := off.toInt.toNat
  have hoffEq : Int64.ofInt (o : Int) = off := int64_ofInt_toInt_toNat hlo
  have hlimM0 : o + 80 < ptrDiffLimit := by rw [hszM] at hlimM; omega
  have hlimF0 : o + foff < ptrDiffLimit := by omega
  have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
  have hpd : rangesPairwiseDisjoint [(o + 80, sizeofTy linked.tags u32Ty), (o + foff, sizeofTy linked.tags fty)] := by
    refine ⟨?_, (fun _ h => by cases h), trivial⟩
    intro r hr; simp at hr; subst hr
    rw [hszM, hszF]
    rcases hdisjSlices with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hsInit : PCMSt m (PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 prev) ∗
      PointsToAny linked.tags b (o + foff) fty) (frameHalfPCM m (writes [.ptr b off])) := by
    have hs := of_frameHalf_disjoint_slices (q := Frac.full) hb (Or.inr hall)
      [(o + 80, sizeofTy linked.tags u32Ty), (o + foff, sizeofTy linked.tags fty)] hpd
      (fun p hp => by simp at hp; rcases hp with rfl | rfl; exact hhiM; exact hhiF)
    refine hs.conseq ?_
    unfold slicesProp
    have hdup := duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk))
    have h1 := raw_pointsToRW_of_readVal (sk := .int .u32) rfl hb hrw hlimM0 halM' hhiM hprevRead
    have h2 := pointsToAny_of_raw_slice (tags := linked.tags) (b := b) (ty := fty) hrw halF' hhiF
    refine (psep_mono hdup (psep_mono_right (psep_emp_right _).mp)).trans ?_
    refine (by pcm_cancel :
      (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
        (PointsToRaw b (o + 80) Frac.full (blkSlice blk (o + 80) (sizeofTy linked.tags u32Ty)) ∗
         PointsToRaw b (o + foff) Frac.full (blkSlice blk (o + foff) (sizeofTy linked.tags fty))) ⊢
      (BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b (o + 80) Frac.full (blkSlice blk (o + 80) (sizeofTy linked.tags u32Ty))) ∗
      (BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b (o + foff) Frac.full (blkSlice blk (o + foff) (sizeofTy linked.tags fty)))).trans ?_
    exact psep_mono h1 h2
  have hfnValid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n fnName (optSet1Spec linked.tags fty ik foff mask) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
      (fun i => opt_set1_body hunq hnc hmask opt_mask_fl hfl (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os fnName [.ptr b off, .int ik bv] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn fnName (.fnPtr .void [.ptr optTy, fty] false)
      [(.ptr b off, .void), (.int ik bv, .void)] [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
  have h1c : castVal m (.ptr optTy) (.ptr b off) = some (.ptr b off) := rfl
  have h2c := castVal_int_self m fty ik hunq bv
  have hco : coerceCallArgs m [.ptr optTy, fty] false [(.ptr b off, .void), (.int ik bv, .void)] =
      some [.ptr b (Int64.ofInt (o : Int)), .int ik bv] := by
    rw [hoffEq]
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1c, h2c, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
        PointsToRW linked.tags b (o + foff) fty (.int ik bv)) (frameHalfPCM m (writes [.ptr b off])) ∧
      rv = .void) := by
    intro n
    refine wp_of_callState_void hd (hfnValid n) rfl hco (g := (b, o, prev, bv))
      (hsInit.intro_pure_left ⟨rfl, hlimM0, hlimF0⟩) trivial rfl ?_
    intro rv m' os' hsPost _
    obtain ⟨_, hsFields⟩ := hsPost.elim_pure_left
    exact ⟨hsFields, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsFields, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  have hmaskPost : readField? linked.tags m' (.ptr b off) "nghttp2_option" "opt_set_mask" =
      some (.int .u32 (prev ||| BitVec.ofNat 32 mask)) :=
    readField_of_pointsToRW opt_mask_fl hlo hsFields
  have hmaskPre : readField? linked.tags m (.ptr b off) "nghttp2_option" "opt_set_mask" =
      some (.int .u32 prev) := by
    unfold readField?; dsimp only; rw [opt_mask_fl]; dsimp only [Bind.bind, Option.bind]
    rw [int64_add_nat_eq hlo]; exact hprevRead
  have hfldPost : readField? linked.tags m' (.ptr b off) "nghttp2_option" fld = some (.int ik bv) :=
    readField_of_pointsToRW hfl hlo (hsFields.conseq (psep_comm _ _).mp)
  exact ⟨fun h => absurd h hneVer, rfl, ⟨⟨prev, hmaskPre, hmaskPost⟩, hfldPost⟩, hfr,
    globalsKept_of_framePreserved_writes kept hdisj hfr⟩

/-! ## 3. Generic `SepLogic.PCM` Proof for Both 2-Field Rate-Limit Setters -/

private def optSet2Spec (tags : TypeEnv) (foff1 foff2 mask : Nat) : PCMFnSpec where
  paramTys := [.ptr optTy, u64Ty, u64Ty]
  retTy := .void
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (b, o, prev, bv1, bv2) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u64 bv1, .int .u64 bv2] ∧
      o + 80 < ptrDiffLimit ∧ o + foff1 < ptrDiffLimit ∧ o + foff2 < ptrDiffLimit⌝ ∗
    PointsToRW tags b (o + 80) u32Ty (.int .u32 prev) ∗
    PointsToAny tags b (o + foff1) u64Ty ∗
    PointsToAny tags b (o + foff2) u64Ty
  post := fun g _ rv =>
    let (b, o, prev, bv1, bv2) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
    PointsToRW tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
    PointsToRW tags b (o + foff2) u64Ty (.int .u64 bv2)

private theorem opt_set2_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fnName fld1 fld2 : String} {foff1 foff2 mask : Nat}
    (hmask : mask < 2 ^ 32)
    (hflMask : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, u32Ty))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") fld1 = some (foff1, u64Ty))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_option") fld2 = some (foff2, u64Ty)) :
    PCMBodyValid prog cfg ext n fnName {
      name := fnName, retTy := .void,
      params := [{ name := "option", ty := .ptr optTy }, { name := "burst", ty := u64Ty }, { name := "rate", ty := u64Ty }],
      variadic := false,
      body := .block [
        .expr (.assign .orEq (.arrow (.var "option") "opt_set_mask") (.lit mask .u32 .U .dec none)),
        .expr (.assign .eq (.arrow (.var "option") fld1) (.var "burst")),
        .expr (.assign .eq (.arrow (.var "option") fld2) (.var "rate"))
      ]
    } (optSet2Spec prog.tags foff1 foff2 mask) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "option", ty := .ptr optTy }, { name := "burst", ty := u64Ty }, { name := "rate", ty := u64Ty }]
    .void (.block [
      .expr (.assign .orEq (.arrow (.var "option") "opt_set_mask") (.lit mask .u32 .U .dec none)),
      .expr (.assign .eq (.arrow (.var "option") fld1) (.var "burst")),
      .expr (.assign .eq (.arrow (.var "option") fld2) (.var "rate"))
    ])
    (optSet2Spec prog.tags foff1 foff2 mask).pre (optSet2Spec prog.tags foff1 foff2 mask).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, optTy, u64Ty]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩ <;> try cases hblen
  rcases g with ⟨b, o, prev, bv1, bv2⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    ParamSlots, optSet2Spec] at hSt ⊢
  obtain ⟨⟨hargs, hlimM, hlim1, hlim2⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha34 with ha3
  subst a1; subst a2; subst a3
  have hlookOpt : (("rate", b3, u64Ty) :: ("burst", b2, u64Ty) :: ("option", b1, .ptr optTy) ::
      (prog.fnStatics fnName ++ prog.globalEnv)).lookup "option" = some (b1, .ptr optTy) := by simp [List.lookup]
  have hlookBurst : (("rate", b3, u64Ty) :: ("burst", b2, u64Ty) :: ("option", b1, .ptr optTy) ::
      (prog.fnStatics fnName ++ prog.globalEnv)).lookup "burst" = some (b2, u64Ty) := by simp [List.lookup]
  have hlookRate : (("rate", b3, u64Ty) :: ("burst", b2, u64Ty) :: ("option", b1, .ptr optTy) ::
      (prog.fnStatics fnName ++ prog.globalEnv)).lookup "rate" = some (b3, u64Ty) := by simp [List.lookup]
  refine WP.of_det rfl ?_
  refine wp_opt_orEq_u32 hlookOpt hflMask hlimM hmask (hSt.conseq (by pcm_cancel :
    (StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (StackSlot prog.tags b2 u64Ty (.int .u64 bv1) ∗
       (StackSlot prog.tags b3 u64Ty (.int .u64 bv2) ∗ pemp))) ∗
      PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 prev) ∗
      PointsToAny prog.tags b (o + foff1) u64Ty ∗
      PointsToAny prog.tags b (o + foff2) u64Ty ⊢
    StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 prev) ∗
      (StackSlot prog.tags b2 u64Ty (.int .u64 bv1) ∗ StackSlot prog.tags b3 u64Ty (.int .u64 bv2) ∗
       PointsToAny prog.tags b (o + foff1) u64Ty ∗ PointsToAny prog.tags b (o + foff2) u64Ty))) (fun m2 hSt2 => ?_)
  refine WP.of_det rfl ?_
  refine wp_opt_assign_int hlookOpt hlookBurst (ik := .u64) rfl rfl hfl1 hlim1 (hSt2.conseq (by pcm_cancel :
    StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
      (StackSlot prog.tags b2 u64Ty (.int .u64 bv1) ∗ StackSlot prog.tags b3 u64Ty (.int .u64 bv2) ∗
       PointsToAny prog.tags b (o + foff1) u64Ty ∗ PointsToAny prog.tags b (o + foff2) u64Ty) ⊢
    StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags b2 u64Ty (.int .u64 bv1) ∗
      PointsToAny prog.tags b (o + foff1) u64Ty ∗
      (StackSlot prog.tags b3 u64Ty (.int .u64 bv2) ∗
       PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
       PointsToAny prog.tags b (o + foff2) u64Ty))) (fun m3 hSt3 => ?_)
  refine WP.of_det rfl ?_
  refine wp_opt_assign_int hlookOpt hlookRate (ik := .u64) rfl rfl hfl2 hlim2 (hSt3.conseq (by pcm_cancel :
    StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags b2 u64Ty (.int .u64 bv1) ∗
      PointsToRW prog.tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
      (StackSlot prog.tags b3 u64Ty (.int .u64 bv2) ∗
       PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
       PointsToAny prog.tags b (o + foff2) u64Ty) ⊢
    StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot prog.tags b3 u64Ty (.int .u64 bv2) ∗
      PointsToAny prog.tags b (o + foff2) u64Ty ∗
      (StackSlot prog.tags b2 u64Ty (.int .u64 bv1) ∗
       PointsToRW prog.tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
       PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask))))) (fun m4 hSt4 => ?_)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m4]
  have hsFree : PCMSt m4 (StackSlot prog.tags b3 u64Ty (.int .u64 bv2) ∗
      StackSlot prog.tags b2 u64Ty (.int .u64 bv1) ∗
      StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜Val.void = .void⌝ ∗
        PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
        PointsToRW prog.tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
        PointsToRW prog.tags b (o + foff2) u64Ty (.int .u64 bv2))) F := by
    refine hSt4.conseq ?_
    refine (by pcm_cancel :
      StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        StackSlot prog.tags b3 u64Ty (.int .u64 bv2) ∗
        PointsToRW prog.tags b (o + foff2) u64Ty (.int .u64 bv2) ∗
        StackSlot prog.tags b2 u64Ty (.int .u64 bv1) ∗
        PointsToRW prog.tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
        PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ⊢
      StackSlot prog.tags b3 u64Ty (.int .u64 bv2) ∗
        StackSlot prog.tags b2 u64Ty (.int .u64 bv1) ∗
        StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
         PointsToRW prog.tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
         PointsToRW prog.tags b (o + foff2) u64Ty (.int .u64 bv2))).trans ?_
    exact psep_mono_right (psep_mono_right (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
  have hsPost : PCMSt (m4.freeStack [b3, b2, b1])
      (⌜Val.void = .void⌝ ∗
        PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
        PointsToRW prog.tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
        PointsToRW prog.tags b (o + foff2) u64Ty (.int .u64 bv2)) F := by
    refine PCMSt.freeStack_step_slot hsFree (fun h1 => ?_)
    refine PCMSt.freeStack_step_slot h1 (fun h2 => ?_)
    refine PCMSt.freeStack_step_slot h2 (fun h3 => ?_)
    exact PCMSt.freeStack_empty h3
  refine WP.of_det rfl ?_
  exact hk .void (m4.freeStack [b3, b2, b1]) os hsPost trivial

private theorem opt_set2_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {fnName fld1 fld2 : String} {foff1 foff2 mask : Nat}
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {optV : Val} {bv1 bv2 : BitVec 64}
    (hfn : linked.fns fnName = some {
      name := fnName, retTy := .void,
      params := [{ name := "option", ty := .ptr optTy }, { name := "burst", ty := u64Ty }, { name := "rate", ty := u64Ty }],
      variadic := false,
      body := .block [
        .expr (.assign .orEq (.arrow (.var "option") "opt_set_mask") (.lit mask .u32 .U .dec none)),
        .expr (.assign .eq (.arrow (.var "option") fld1) (.var "burst")),
        .expr (.assign .eq (.arrow (.var "option") fld2) (.var "rate"))
      ]
    })
    (hproto : linked.fnProtos fnName = some (.void, [.ptr optTy, u64Ty, u64Ty], false))
    (hfl1 : fieldLayout? linked.tags (.structTy "nghttp2_option") fld1 = some (foff1, u64Ty))
    (hfl2 : fieldLayout? linked.tags (.structTy "nghttp2_option") fld2 = some (foff2, u64Ty))
    (hfit1 : foff1 + 8 ≤ 80) (hfit2 : foff2 + 8 ≤ 80) (hdisj12 : foff1 + 8 ≤ foff2)
    (hdvd1 : 8 ∣ foff1) (hdvd2 : 8 ∣ foff2)
    (hmask : mask < 2 ^ 32)
    (hneVerB : (fnName == "nghttp2_version") = false)
    (hpre : StructCell prog.tags (LibGlobals os0.errnoBlk m0) m optV "nghttp2_option" ∧
            FieldInit prog.tags m optV "nghttp2_option" "opt_set_mask") :
    ∃ s, callState prog env m os fnName [optV, .int .u64 bv1, .int .u64 bv2] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy .void rv ∧
        (match rv with
         | .void => OptSetPost prog.tags m m' optV mask fld1 (.int .u64 bv1) ∧
                    FieldEq prog.tags m' optV "nghttp2_option" fld2 (.int .u64 bv2)
         | _ => False) ∧
        FramePreserved m m' (writes [optV]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  have hneVer : fnName ≠ "nghttp2_version" := fun h => by subst h; simp at hneVerB
  obtain ⟨⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩, hinitMask⟩ := hpre
  have hszM : sizeofTy linked.tags u32Ty = 4 := sizeofTy_scalar linked.tags (sk := .int .u32) rfl
  have halM : alignofTy linked.tags u32Ty = 4 := alignofTy_scalar linked.tags (sk := .int .u32) rfl
  have hsz8 : sizeofTy linked.tags u64Ty = 8 := sizeofTy_scalar linked.tags (sk := .int .u64) rfl
  have hal8 : alignofTy linked.tags u64Ty = 8 := alignofTy_scalar linked.tags (sk := .int .u64) rfl
  obtain ⟨hlo, hhiM, hlimM, halM'⟩ := field_align_bounds_of_structCell hin hal opt_mask_fl
    (by rw [opt_size, hszM]; decide) (by rw [opt_align, halM]; decide) (by rw [halM]; decide)
  obtain ⟨_, hhi1, hlim1, hal1'⟩ := field_align_bounds_of_structCell hin hal hfl1
    (by rw [opt_size, hsz8]; omega) (by rw [opt_align, hal8]; decide) (by rw [hal8]; exact hdvd1)
  obtain ⟨_, hhi2, hlim2, hal2'⟩ := field_align_bounds_of_structCell hin hal hfl2
    (by rw [opt_size, hsz8]; omega) (by rw [opt_align, hal8]; decide) (by rw [hal8]; exact hdvd2)
  obtain ⟨prev, hprevRead⟩ := unpack_opt_u32 hlo opt_mask_fl hinitMask
  let o := off.toInt.toNat
  have hoffEq : Int64.ofInt (o : Int) = off := int64_ofInt_toInt_toNat hlo
  have hlimM0 : o + 80 < ptrDiffLimit := by rw [hszM] at hlimM; omega
  have hlim10 : o + foff1 < ptrDiffLimit := by omega
  have hlim20 : o + foff2 < ptrDiffLimit := by omega
  have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
  have hpd : rangesPairwiseDisjoint
      [(o + 80, sizeofTy linked.tags u32Ty), (o + foff1, sizeofTy linked.tags u64Ty),
       (o + foff2, sizeofTy linked.tags u64Ty)] := by
    rw [hszM, hsz8]
    refine ⟨?_, ?_, (fun _ h => by cases h), trivial⟩
    · intro r hr; simp at hr; rcases hr with rfl | rfl <;> exact Or.inr (by omega)
    · intro r hr; simp at hr; subst hr; exact Or.inl (by omega)
  have hsInit : PCMSt m (PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 prev) ∗
      PointsToAny linked.tags b (o + foff1) u64Ty ∗ PointsToAny linked.tags b (o + foff2) u64Ty)
      (frameHalfPCM m (writes [.ptr b off])) := by
    have hs := of_frameHalf_disjoint_slices (q := Frac.full) hb (Or.inr hall)
      [(o + 80, sizeofTy linked.tags u32Ty), (o + foff1, sizeofTy linked.tags u64Ty),
       (o + foff2, sizeofTy linked.tags u64Ty)] hpd
      (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl; exact hhiM; exact hhi1; exact hhi2)
    refine hs.conseq ?_
    unfold slicesProp
    have hdup := duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk))
    have hdup3 : BlockInfo b (BlockMeta.ofBlock blk) ⊢
        BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk) :=
      hdup.trans (psep_mono_right hdup)
    have h1 := raw_pointsToRW_of_readVal (sk := .int .u32) rfl hb hrw hlimM0 halM' hhiM hprevRead
    have h2 := pointsToAny_of_raw_slice (tags := linked.tags) (b := b) (ty := u64Ty) hrw hal1' hhi1
    have h3 := pointsToAny_of_raw_slice (tags := linked.tags) (b := b) (ty := u64Ty) hrw hal2' hhi2
    refine (psep_mono hdup3 (psep_mono_right (psep_mono_right (psep_emp_right _).mp))).trans ?_
    refine (by pcm_cancel :
      (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
        (PointsToRaw b (o + 80) Frac.full (blkSlice blk (o + 80) (sizeofTy linked.tags u32Ty)) ∗
         PointsToRaw b (o + foff1) Frac.full (blkSlice blk (o + foff1) (sizeofTy linked.tags u64Ty)) ∗
         PointsToRaw b (o + foff2) Frac.full (blkSlice blk (o + foff2) (sizeofTy linked.tags u64Ty))) ⊢
      (BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b (o + 80) Frac.full (blkSlice blk (o + 80) (sizeofTy linked.tags u32Ty))) ∗
      (BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b (o + foff1) Frac.full (blkSlice blk (o + foff1) (sizeofTy linked.tags u64Ty))) ∗
      (BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b (o + foff2) Frac.full (blkSlice blk (o + foff2) (sizeofTy linked.tags u64Ty)))).trans ?_
    exact psep_mono h1 (psep_mono h2 h3)
  have hfnValid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n fnName (optSet2Spec linked.tags foff1 foff2 mask) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
      (fun i => opt_set2_body hmask opt_mask_fl hfl1 hfl2 (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os fnName [.ptr b off, .int .u64 bv1, .int .u64 bv2] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn fnName (.fnPtr .void [.ptr optTy, u64Ty, u64Ty] false)
      [(.ptr b off, .void), (.int .u64 bv1, .void), (.int .u64 bv2, .void)] [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
  have h1c : castVal m (.ptr optTy) (.ptr b off) = some (.ptr b off) := rfl
  have h2c := castVal_int_self m u64Ty .u64 rfl bv1
  have h3c := castVal_int_self m u64Ty .u64 rfl bv2
  have hco : coerceCallArgs m [.ptr optTy, u64Ty, u64Ty] false
      [(.ptr b off, .void), (.int .u64 bv1, .void), (.int .u64 bv2, .void)] =
      some [.ptr b (Int64.ofInt (o : Int)), .int .u64 bv1, .int .u64 bv2] := by
    rw [hoffEq]
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1c, h2c, h3c, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
        PointsToRW linked.tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
        PointsToRW linked.tags b (o + foff2) u64Ty (.int .u64 bv2)) (frameHalfPCM m (writes [.ptr b off])) ∧
      rv = .void) := by
    intro n
    refine wp_of_callState_void hd (hfnValid n) rfl hco (g := (b, o, prev, bv1, bv2))
      (hsInit.intro_pure_left ⟨rfl, hlimM0, hlim10, hlim20⟩) trivial rfl ?_
    intro rv m' os' hsPost _
    obtain ⟨_, hsFields⟩ := hsPost.elim_pure_left
    exact ⟨hsFields, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsFields, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  have hmaskPost : readField? linked.tags m' (.ptr b off) "nghttp2_option" "opt_set_mask" =
      some (.int .u32 (prev ||| BitVec.ofNat 32 mask)) :=
    readField_of_pointsToRW opt_mask_fl hlo hsFields
  have hmaskPre : readField? linked.tags m (.ptr b off) "nghttp2_option" "opt_set_mask" =
      some (.int .u32 prev) := by
    unfold readField?; dsimp only; rw [opt_mask_fl]; dsimp only [Bind.bind, Option.bind]
    rw [int64_add_nat_eq hlo]; exact hprevRead
  have hfld1Post : readField? linked.tags m' (.ptr b off) "nghttp2_option" fld1 = some (.int .u64 bv1) :=
    readField_of_pointsToRW hfl1 hlo (hsFields.conseq (by pcm_cancel :
      PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
        PointsToRW linked.tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
        PointsToRW linked.tags b (o + foff2) u64Ty (.int .u64 bv2) ⊢
      PointsToRW linked.tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
        (PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
         PointsToRW linked.tags b (o + foff2) u64Ty (.int .u64 bv2))))
  have hfld2Post : readField? linked.tags m' (.ptr b off) "nghttp2_option" fld2 = some (.int .u64 bv2) :=
    readField_of_pointsToRW hfl2 hlo (hsFields.conseq (by pcm_cancel :
      PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
        PointsToRW linked.tags b (o + foff1) u64Ty (.int .u64 bv1) ∗
        PointsToRW linked.tags b (o + foff2) u64Ty (.int .u64 bv2) ⊢
      PointsToRW linked.tags b (o + foff2) u64Ty (.int .u64 bv2) ∗
        (PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 (prev ||| BitVec.ofNat 32 mask)) ∗
         PointsToRW linked.tags b (o + foff1) u64Ty (.int .u64 bv1))))
  exact ⟨fun h => absurd h hneVer, rfl, ⟨⟨⟨prev, hmaskPre, hmaskPost⟩, hfld1Post⟩, hfld2Post⟩, hfr,
    globalsKept_of_framePreserved_writes kept hdisj hfr⟩

/-! ## 4. `nghttp2_option_set_builtin_recv_extension_type` (`switch`) -/

private def optBuiltinSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr optTy, u8Ty]
  retTy := .void
  ghost := Option (BlockId × Nat × BitVec 32 × BitVec 32) × Val × BitVec 8
  pre := fun g args =>
    let (st?, optV, tv) := g
    ⌜args = [optV, .int .u8 tv]⌝ ∗
    match st? with
    | none => ⌜tv.toNat ≠ 10 ∧ tv.toNat ≠ 12 ∧ tv.toNat ≠ 16⌝
    | some (b, o, pM, pB) =>
      ⌜optV = .ptr b (Int64.ofInt (o : Int)) ∧ o + 80 < ptrDiffLimit ∧ o + 92 < ptrDiffLimit ∧
        (tv.toNat = 10 ∨ tv.toNat = 12 ∨ tv.toNat = 16)⌝ ∗
      PointsToRW tags b (o + 80) u32Ty (.int .u32 pM) ∗
      PointsToRW tags b (o + 92) u32Ty (.int .u32 pB)
  post := fun g _ rv =>
    let (st?, _, tv) := g
    ⌜rv = .void⌝ ∗
    match st? with
    | none => pemp
    | some (b, o, pM, pB) =>
      let bmask := if tv.toNat == 10 then 1 else if tv.toNat == 12 then 2 else 4
      PointsToRW tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 128)) ∗
      PointsToRW tags b (o + 92) u32Ty (.int .u32 (pB ||| BitVec.ofNat 32 bmask))

private theorem opt_builtin_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflM : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, u32Ty))
    (hflB : fieldLayout? prog.tags (.structTy "nghttp2_option") "builtin_recv_ext_types" = some (92, u32Ty)) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_builtin_recv_extension_type"
      optionTU_fn_nghttp2_option_set_builtin_recv_extension_type
      (optBuiltinSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "option", ty := .ptr optTy }, { name := "type", ty := u8Ty }]
    .void
    optionTU_fn_nghttp2_option_set_builtin_recv_extension_type.body
    (optBuiltinSpec prog.tags).pre (optBuiltinSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, optTy, u8Ty]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨st?, optV, tv⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    ParamSlots, optBuiltinSpec] at hSt ⊢
  obtain ⟨hargs, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  subst a1; subst a2
  have hlookType : (("type", b2, u8Ty) :: ("option", b1, .ptr optTy) ::
      (prog.fnStatics "nghttp2_option_set_builtin_recv_extension_type" ++ prog.globalEnv)).lookup "type" =
      some (b2, u8Ty) := by simp [List.lookup]
  have hlookOpt : (("type", b2, u8Ty) :: ("option", b1, .ptr optTy) ::
      (prog.fnStatics "nghttp2_option_set_builtin_recv_extension_type" ++ prog.globalEnv)).lookup "option" =
      some (b1, .ptr optTy) := by simp [List.lookup]
  have hreadType := PCMSt.read_stackSlot rfl (hSt.conseq (by
    refine (psep_mono_left (psep_mono_right (psep_emp_right _).mp)).trans ?_
    refine (psep_mono_left (psep_comm _ _).mp).trans (psep_assoc _ _ _).mp))
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookType, hreadType, u8Ty, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
  cases st? with
  | none =>
    obtain ⟨⟨hne10, hne12, hne16⟩, hSt⟩ := (hSt.conseq (psep_comm _ _).mp).elim_pure_left
    have hsw : findSwitchTarget (tv.toNat : Int)
        (CStmt.block [
          CStmt.caseStmt 10 CStmt.nop,
          CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "opt_set_mask") (CExpr.lit 128 .u32 .U)),
          CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "builtin_recv_ext_types") (CExpr.lit 1 .u32 .U)),
          CStmt.returnStmt none,
          CStmt.caseStmt 12 CStmt.nop,
          CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "opt_set_mask") (CExpr.lit 128 .u32 .U)),
          CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "builtin_recv_ext_types") (CExpr.lit 2 .u32 .U)),
          CStmt.returnStmt none,
          CStmt.caseStmt 16 CStmt.nop,
          CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "opt_set_mask") (CExpr.lit 128 .u32 .U)),
          CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "builtin_recv_ext_types") (CExpr.lit 4 .u32 .U)),
          CStmt.returnStmt none,
          CStmt.defaultStmt CStmt.nop,
          CStmt.returnStmt none]) = some (.block [.nop, .returnStmt none]) := by
      have h10 : ((10 : Int) == (tv.toNat : Int)) = false := beq_false_of_ne (by omega)
      have h12 : ((12 : Int) == (tv.toNat : Int)) = false := beq_false_of_ne (by omega)
      have h16 : ((16 : Int) == (tv.toNat : Int)) = false := beq_false_of_ne (by omega)
      have hcaseNe : ∀ (x v : Int) (rest : List CStmt), (v == x) = false →
          findSwitchList x false (.caseStmt v .nop :: rest) = findSwitchList x false rest := by
        intro x v rest hne
        change (match (if !false && v == x then some CStmt.nop else none) with
          | some found => some (found :: rest) | none => findSwitchList x false rest) = _
        simp [hne]
      have hother : ∀ (x : Int) (s : CStmt) (rest : List CStmt),
          findSwitchStmt x false s = none →
          findSwitchList x false (s :: rest) = findSwitchList x false rest := by
        intro x s rest hn
        change (match findSwitchStmt x false s with
          | some found => some (found :: rest) | none => findSwitchList x false rest) = _
        rw [hn]
      have hF : findSwitchStmt (tv.toNat : Int) false
          (CStmt.block [
            CStmt.caseStmt 10 CStmt.nop,
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "opt_set_mask") (CExpr.lit 128 .u32 .U)),
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "builtin_recv_ext_types") (CExpr.lit 1 .u32 .U)),
            CStmt.returnStmt none,
            CStmt.caseStmt 12 CStmt.nop,
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "opt_set_mask") (CExpr.lit 128 .u32 .U)),
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "builtin_recv_ext_types") (CExpr.lit 2 .u32 .U)),
            CStmt.returnStmt none,
            CStmt.caseStmt 16 CStmt.nop,
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "opt_set_mask") (CExpr.lit 128 .u32 .U)),
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "builtin_recv_ext_types") (CExpr.lit 4 .u32 .U)),
            CStmt.returnStmt none,
            CStmt.defaultStmt CStmt.nop,
            CStmt.returnStmt none]) = none := by
        change Option.map CStmt.block (findSwitchList (tv.toNat : Int) false _) = none
        rw [hcaseNe _ _ _ h10, hother _ _ _ rfl, hother _ _ _ rfl, hother _ _ _ rfl,
          hcaseNe _ _ _ h12, hother _ _ _ rfl, hother _ _ _ rfl, hother _ _ _ rfl,
          hcaseNe _ _ _ h16, hother _ _ _ rfl, hother _ _ _ rfl, hother _ _ _ rfl,
          hother _ _ _ rfl, hother _ _ _ rfl]
        rfl
      have hT : findSwitchStmt (tv.toNat : Int) true
          (CStmt.block [
            CStmt.caseStmt 10 CStmt.nop,
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "opt_set_mask") (CExpr.lit 128 .u32 .U)),
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "builtin_recv_ext_types") (CExpr.lit 1 .u32 .U)),
            CStmt.returnStmt none,
            CStmt.caseStmt 12 CStmt.nop,
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "opt_set_mask") (CExpr.lit 128 .u32 .U)),
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "builtin_recv_ext_types") (CExpr.lit 2 .u32 .U)),
            CStmt.returnStmt none,
            CStmt.caseStmt 16 CStmt.nop,
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "opt_set_mask") (CExpr.lit 128 .u32 .U)),
            CStmt.expr (CExpr.assign .orEq ((CExpr.var "option").arrow "builtin_recv_ext_types") (CExpr.lit 4 .u32 .U)),
            CStmt.returnStmt none,
            CStmt.defaultStmt CStmt.nop,
            CStmt.returnStmt none]) = some (.block [.nop, .returnStmt none]) := rfl
      unfold findSwitchTarget; rw [hF]; exact hT
    refine WP.of_det (by
      change some (DetStep.next (match findSwitchTarget (tv.toNat : Int) _ with
        | some tgt => RunState.running (.stmt tgt) _ _ _ _ _
        | none => _)) = _
      rw [hsw]) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    simp only [freeStack_nil]
    have hsFree : PCMSt m1 (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
        StackSlot prog.tags b1 (.ptr optTy) optV ∗ (⌜Val.void = .void⌝ ∗ pemp)) F := by
      refine hSt.conseq ?_
      refine (by pcm_cancel :
        StackSlot prog.tags b1 (.ptr optTy) optV ∗ (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗ pemp) ⊢
        StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗ StackSlot prog.tags b1 (.ptr optTy) optV ∗ pemp).trans ?_
      exact psep_mono_right (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
    have hsPost : PCMSt (m1.freeStack [b2, b1]) (⌜Val.void = .void⌝ ∗ pemp) F := by
      refine PCMSt.freeStack_step_slot hsFree (fun h1 => ?_)
      refine PCMSt.freeStack_step_slot h1 (fun h2 => ?_)
      exact PCMSt.freeStack_empty h2
    exact hk .void (m1.freeStack [b2, b1]) os hsPost trivial
  | some st =>
    rcases st with ⟨b, o, pM, pB⟩
    obtain ⟨⟨rfl, hlimM, hlimB, htv⟩, hSt⟩ := hSt.elim_pure_sep_right
    have runArm : ∀ (bm : Nat) (hbm : bm < 2 ^ 32) (rest : List CStmt),
        bm = (if tv.toNat == 10 then 1 else if tv.toNat == 12 then 2 else 4) →
        WP prog cfg ext n (.running (.stmt (.block (
          .nop ::
          .expr (.assign .orEq (.arrow (.var "option") "opt_set_mask") (.lit 128 .u32 .U .dec none)) ::
          .expr (.assign .orEq (.arrow (.var "option") "builtin_recv_ext_types") (.lit bm .u32 .U .dec none)) ::
          .returnStmt none :: rest)))
          (("type", b2, u8Ty) :: ("option", b1, .ptr optTy) ::
            (prog.fnStatics "nghttp2_option_set_builtin_recv_extension_type" ++ prog.globalEnv))
          [] m1 os (.switchCont (.blockEnd
            (("type", b2, u8Ty) :: ("option", b1, .ptr optTy) ::
              (prog.fnStatics "nghttp2_option_set_builtin_recv_extension_type" ++ prog.globalEnv))
            [b2, b1] (.callFrame env blks .void
              optionTU_fn_nghttp2_option_set_builtin_recv_extension_type.body fs ctx k)))) Φ := by
      intro bm hbm rest hbmEq
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine wp_opt_orEq_u32 (mask := 128) hlookOpt hflM hlimM (by decide) (hSt.conseq (by pcm_cancel :
        (StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
          (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗ pemp)) ∗
          PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 pM) ∗
          PointsToRW prog.tags b (o + 92) u32Ty (.int .u32 pB) ⊢
        StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 pM) ∗
          (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
           PointsToRW prog.tags b (o + 92) u32Ty (.int .u32 pB)))) (fun m2 hSt2 => ?_)
      refine WP.of_det rfl ?_
      refine wp_opt_orEq_u32 hlookOpt hflB hlimB hbm (hSt2.conseq (by pcm_cancel :
        StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 128)) ∗
          (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
           PointsToRW prog.tags b (o + 92) u32Ty (.int .u32 pB)) ⊢
        StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsToRW prog.tags b (o + 92) u32Ty (.int .u32 pB) ∗
          (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
           PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 128))))) (fun m3 hSt3 => ?_)
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      simp only [freeStack_nil]
      have hsFree : PCMSt m3 (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
          StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
          (⌜Val.void = .void⌝ ∗
            PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 128)) ∗
            PointsToRW prog.tags b (o + 92) u32Ty (.int .u32 (pB ||| BitVec.ofNat 32 bm)))) F := by
        refine hSt3.conseq ?_
        refine (by pcm_cancel :
          StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
            PointsToRW prog.tags b (o + 92) u32Ty (.int .u32 (pB ||| BitVec.ofNat 32 bm)) ∗
            StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
            PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 128)) ⊢
          StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
            StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
            (PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 128)) ∗
             PointsToRW prog.tags b (o + 92) u32Ty (.int .u32 (pB ||| BitVec.ofNat 32 bm)))).trans ?_
        exact psep_mono_right (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
      have hsPost : PCMSt (m3.freeStack [b2, b1])
          (⌜Val.void = .void⌝ ∗
            PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 128)) ∗
            PointsToRW prog.tags b (o + 92) u32Ty (.int .u32 (pB ||| BitVec.ofNat 32 bm))) F := by
        refine PCMSt.freeStack_step_slot hsFree (fun h1 => ?_)
        refine PCMSt.freeStack_step_slot h1 (fun h2 => ?_)
        exact PCMSt.freeStack_empty h2
      rw [hbmEq] at hsPost
      exact hk .void (m3.freeStack [b2, b1]) os hsPost trivial
    rcases htv with h10 | h12 | h16
    · have hEq : tv = 10#8 := BitVec.eq_of_toNat_eq h10; subst hEq
      refine WP.of_det rfl ?_; exact runArm 1 (by decide) _ rfl
    · have hEq : tv = 12#8 := BitVec.eq_of_toNat_eq h12; subst hEq
      refine WP.of_det rfl ?_; exact runArm 2 (by decide) _ rfl
    · have hEq : tv = 16#8 := BitVec.eq_of_toNat_eq h16; subst hEq
      refine WP.of_det rfl ?_; exact runArm 4 (by decide) _ rfl

private theorem opt_builtin_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {optV : Val} {tv : BitVec 8}
    (hoptTy : ValHasCTy (.ptr optTy) optV)
    (hpre :
      ((UInt8.ofBitVec tv).toNat = 10 ∨ (UInt8.ofBitVec tv).toNat = 12 ∨ (UInt8.ofBitVec tv).toNat = 16) →
        StructCell prog.tags (LibGlobals os0.errnoBlk m0) m optV "nghttp2_option" ∧
        FieldInit prog.tags m optV "nghttp2_option" "opt_set_mask" ∧
        FieldInit prog.tags m optV "nghttp2_option" "builtin_recv_ext_types") :
    ∃ s, callState prog env m os "nghttp2_option_set_builtin_recv_extension_type" [optV, .int .u8 tv] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy .void rv ∧
        (match rv with
         | .void =>
           ((UInt8.ofBitVec tv).toNat = 10 ∨ (UInt8.ofBitVec tv).toNat = 12 ∨ (UInt8.ofBitVec tv).toNat = 16) →
             FieldInit prog.tags m' optV "nghttp2_option" "opt_set_mask" ∧
             FieldInit prog.tags m' optV "nghttp2_option" "builtin_recv_ext_types"
         | _ => False) ∧
        FramePreserved m m' (writes [optV]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  have hoptShape : optV = .null ∨ ∃ b off, optV = .ptr b off := by
    simpa [ValHasCTy, CTy.unqual] using hoptTy
  have hfn : linked.fns "nghttp2_option_set_builtin_recv_extension_type" =
      some optionTU_fn_nghttp2_option_set_builtin_recv_extension_type := rfl
  have hproto : linked.fnProtos "nghttp2_option_set_builtin_recv_extension_type" =
      some (.void, [.ptr optTy, u8Ty], false) := rfl
  have hfnValid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n
      "nghttp2_option_set_builtin_recv_extension_type" (optBuiltinSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
      (fun i => opt_builtin_body opt_mask_fl opt_builtin_fl (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_option_set_builtin_recv_extension_type" [optV, .int .u8 tv] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_option_set_builtin_recv_extension_type"
      (.fnPtr .void [.ptr optTy, u8Ty] false) [(optV, .void), (.int .u8 tv, .void)] [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs
    rcases hoptShape with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hco : coerceCallArgs m [.ptr optTy, u8Ty] false [(optV, .void), (.int .u8 tv, .void)] = some [optV, .int .u8 tv] := by
    have h1c : castVal m (.ptr optTy) optV = some optV := by
      rcases hoptShape with rfl | ⟨_, _, rfl⟩ <;> rfl
    have h2c := castVal_int_self m u8Ty .u8 rfl tv
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1c, h2c, pure, Pure.pure]
  by_cases hact : (UInt8.ofBitVec tv).toNat = 10 ∨ (UInt8.ofBitVec tv).toNat = 12 ∨ (UInt8.ofBitVec tv).toNat = 16
  · have htvDisj : tv.toNat = 10 ∨ tv.toNat = 12 ∨ tv.toNat = 16 := by
      simpa [UInt8.toNat] using hact
    obtain ⟨⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩, hinitM, hinitB⟩ := hpre hact
    have hsz4 : sizeofTy linked.tags u32Ty = 4 := sizeofTy_scalar linked.tags (sk := .int .u32) rfl
    have hal4 : alignofTy linked.tags u32Ty = 4 := alignofTy_scalar linked.tags (sk := .int .u32) rfl
    obtain ⟨hlo, hhiM, hlimM, halM'⟩ := field_align_bounds_of_structCell hin hal opt_mask_fl
      (by rw [opt_size, hsz4]; decide) (by rw [opt_align, hal4]; decide) (by rw [hal4]; decide)
    obtain ⟨_, hhiB, hlimB, halB'⟩ := field_align_bounds_of_structCell hin hal opt_builtin_fl
      (by rw [opt_size, hsz4]; decide) (by rw [opt_align, hal4]; decide) (by rw [hal4]; decide)
    obtain ⟨pM, hpM⟩ := unpack_opt_u32 hlo opt_mask_fl hinitM
    obtain ⟨pB, hpB⟩ := unpack_opt_u32 hlo opt_builtin_fl hinitB
    let o := off.toInt.toNat
    have hoffEq : Int64.ofInt (o : Int) = off := int64_ofInt_toInt_toNat hlo
    have hlimM0 : o + 80 < ptrDiffLimit := by rw [hsz4] at hlimM; omega
    have hlimB0 : o + 92 < ptrDiffLimit := by rw [hsz4] at hlimB; omega
    have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
    have hpd : rangesPairwiseDisjoint [(o + 80, sizeofTy linked.tags u32Ty), (o + 92, sizeofTy linked.tags u32Ty)] := by
      rw [hsz4]; refine ⟨?_, (fun _ h => by cases h), trivial⟩; intro r hr; simp at hr; subst hr; exact Or.inl (by omega)
    have hsInit : PCMSt m (PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 pM) ∗
        PointsToRW linked.tags b (o + 92) u32Ty (.int .u32 pB)) (frameHalfPCM m (writes [.ptr b off])) := by
      have hs := of_frameHalf_disjoint_slices (q := Frac.full) hb (Or.inr hall)
        [(o + 80, sizeofTy linked.tags u32Ty), (o + 92, sizeofTy linked.tags u32Ty)] hpd
        (fun p hp => by simp at hp; rcases hp with rfl | rfl; exact hhiM; exact hhiB)
      refine hs.conseq ?_
      unfold slicesProp
      have hdup := duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk))
      have h1 := raw_pointsToRW_of_readVal (sk := .int .u32) rfl hb hrw hlimM0 halM' hhiM hpM
      have h2 := raw_pointsToRW_of_readVal (sk := .int .u32) rfl hb hrw hlimB0 halB' hhiB hpB
      refine (psep_mono hdup (psep_mono_right (psep_emp_right _).mp)).trans ?_
      refine (by pcm_cancel :
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
          (PointsToRaw b (o + 80) Frac.full (blkSlice blk (o + 80) (sizeofTy linked.tags u32Ty)) ∗
           PointsToRaw b (o + 92) Frac.full (blkSlice blk (o + 92) (sizeofTy linked.tags u32Ty))) ⊢
        (BlockInfo b (BlockMeta.ofBlock blk) ∗
          PointsToRaw b (o + 80) Frac.full (blkSlice blk (o + 80) (sizeofTy linked.tags u32Ty))) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗
          PointsToRaw b (o + 92) Frac.full (blkSlice blk (o + 92) (sizeofTy linked.tags u32Ty)))).trans ?_
      exact psep_mono h1 h2
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 128)) ∗
          PointsToRW linked.tags b (o + 92) u32Ty
            (.int .u32 (pB ||| BitVec.ofNat 32 (if tv.toNat == 10 then 1 else if tv.toNat == 12 then 2 else 4))))
          (frameHalfPCM m (writes [.ptr b off])) ∧ rv = .void) := by
      intro n
      have hpreSt : PCMSt m ((optBuiltinSpec linked.tags).pre (some (b, o, pM, pB), .ptr b off, tv)
          [.ptr b off, .int .u8 tv]) (frameHalfPCM m (writes [.ptr b off])) := by
        show PCMSt m (⌜[Val.ptr b off, Val.int .u8 tv] = [Val.ptr b off, Val.int .u8 tv]⌝ ∗
          ⌜Val.ptr b off = Val.ptr b (Int64.ofInt (o : Int)) ∧ o + 80 < ptrDiffLimit ∧ o + 92 < ptrDiffLimit ∧
            (tv.toNat = 10 ∨ tv.toNat = 12 ∨ tv.toNat = 16)⌝ ∗
          PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 pM) ∗
          PointsToRW linked.tags b (o + 92) u32Ty (.int .u32 pB)) (frameHalfPCM m (writes [.ptr b off]))
        exact (hsInit.intro_pure_left ⟨congrArg (Val.ptr b) hoffEq.symm, hlimM0, hlimB0, htvDisj⟩).intro_pure_left rfl
      refine wp_of_callState_void hd (hfnValid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨_, hsFields⟩ := hsPost.elim_pure_left
      exact ⟨hsFields, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsFields, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hM := readField_of_pointsToRW opt_mask_fl hlo hsFields
    have hB := readField_of_pointsToRW opt_builtin_fl hlo (hsFields.conseq (psep_comm _ _).mp)
    refine ⟨rfl, fun _ => ⟨by unfold FieldInit; rw [hM]; rfl, by unfold FieldInit; rw [hB]; rfl⟩,
      hfr, globalsKept_of_framePreserved_writes kept hdisj hfr⟩
  · have hne : tv.toNat ≠ 10 ∧ tv.toNat ≠ 12 ∧ tv.toNat ≠ 16 := by
      simp only [not_or, UInt8.toNat] at hact
      exact ⟨hact.1, hact.2.1, hact.2.2⟩
    have hsEmpty : PCMSt m pemp (frameHalfPCM m (writes [])) :=
      ⟨Heaplet.empty, rfl, Heaplet.compat_empty_left _, by
        rw [Heaplet.op_empty_left]; exact validIn_frameHalfPCM m (writes [])⟩
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ rv = .void) := by
      intro n
      have hpreSt : PCMSt m ((optBuiltinSpec linked.tags).pre (none, optV, tv)
          [optV, .int .u8 tv]) (frameHalfPCM m (writes [])) := by
        show PCMSt m (⌜[optV, .int .u8 tv] = [optV, .int .u8 tv]⌝ ∗
          ⌜tv.toNat ≠ 10 ∧ tv.toNat ≠ 12 ∧ tv.toNat ≠ 16⌝) (frameHalfPCM m (writes []))
        exact ((hsEmpty.intro_pure_left hne).conseq (psep_emp_right _).mp).intro_pure_left rfl
      refine wp_of_callState_void hd (hfnValid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨_, hsE⟩ := hsPost.elim_pure_left
      exact ⟨hsE, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, rfl, hfr0⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    exact ⟨rfl, fun h => absurd h hact,
      ⟨fun k h1 _ => hfr0.1 k h1 (by simp [writes]),
       fun k h1 h2 h3 _ => hfr0.2 k h1 h2 h3 (by simp [writes])⟩,
      globalsKept_of_framePreserved_empty kept hfr0⟩

/-! ## 5. `set_ext_type` + `nghttp2_option_set_user_recv_extension_type` -/

private def setExtTypeSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr u8Ty, u8Ty]
  retTy := .void
  ghost := BlockId × Nat × BitVec 8 × BitVec 8
  pre := fun g args =>
    let (b, o, tv, oldByte) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u8 tv] ∧
      o + tv.toNat / 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags b (o + tv.toNat / 8) u8Ty (.int .u8 oldByte)
  post := fun g _ rv =>
    let (b, o, tv, oldByte) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b (o + tv.toNat / 8) u8Ty
      (.int .u8 (BitVec.ofNat 8 (oldByte.toNat ||| (1 <<< (tv.toNat &&& 7)))))

private theorem set_ext_type_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "set_ext_type" optionTU_fn_set_ext_type (setExtTypeSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "ext_types", ty := .ptr u8Ty }, { name := "type", ty := u8Ty }]
    .void
    optionTU_fn_set_ext_type.body
    (setExtTypeSpec prog.tags).pre (setExtTypeSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, u8Ty]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨b, o, tv, oldByte⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    ParamSlots, setExtTypeSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  subst a1; subst a2
  let idx := tv.toNat / 8
  have htvLt : tv.toNat < 256 := tv.isLt
  have hidxLt : idx < 32 := by omega
  have hlookExt : (("type", b2, u8Ty) :: ("ext_types", b1, .ptr u8Ty) ::
      (prog.fnStatics "set_ext_type" ++ prog.globalEnv)).lookup "ext_types" = some (b1, .ptr u8Ty) := by simp [List.lookup]
  have hlookType : (("type", b2, u8Ty) :: ("ext_types", b1, .ptr u8Ty) ::
      (prog.fnStatics "set_ext_type" ++ prog.globalEnv)).lookup "type" = some (b2, u8Ty) := by simp [List.lookup]
  have hreadExt := PCMSt.read_stackSlot rfl (hSt.conseq (by pcm_cancel :
    (StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
      (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗ pemp)) ∗
      PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 oldByte) ⊢
    StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
      (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
       PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 oldByte))))
  have hreadType := PCMSt.read_stackSlot rfl (hSt.conseq (by pcm_cancel :
    (StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
      (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗ pemp)) ∗
      PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 oldByte) ⊢
    StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
      (StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 oldByte))))
  have hreadCell := PCMSt.readPointsToRW rfl (hSt.conseq (by pcm_cancel :
    (StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
      (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗ pemp)) ∗
      PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 oldByte) ⊢
    PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 oldByte) ∗
      (StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
       StackSlot prog.tags b2 u8Ty (.int .u8 tv))))
  have hszU8 : sizeofTy prog.tags u8Ty = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  have hdiv : applyBinary cfg prog.tags m1 .div (.int .u8 tv) u8Ty.decay (.int .i32 8#32) (.int .i32) =
      some (.int .i32 (BitVec.ofNat 32 idx), .int .i32) := by
    change ((ofIntExact .i32 (Int.tdiv (BitVec.ofInt 32 (tv.toNat : Int)).toInt 8)).bind
      fun x => some (x, CTy.int .i32)) = _
    have h1 : (BitVec.ofInt 32 (tv.toNat : Int)).toInt = (tv.toNat : Int) := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [h1, Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : Int) ≤ tv.toNat)]
    have hdivEq : (tv.toNat : Int) / 8 = (idx : Int) := by simp [idx]
    rw [hdivEq]
    have hinR : IntKind.i32.inRange (idx : Int) = true := by
      change (decide ((-2147483648 : Int) ≤ (idx : Int)) && decide ((idx : Int) ≤ 2147483647)) = true
      simp; omega
    simp [ofIntExact, hinR, BitVec.ofInt_natCast]; rfl
  have hidxToInt : (BitVec.ofNat 32 idx).toInt = (idx : Int) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hevalPtrAdd : evalPtrAdd cfg prog.tags m1 (.ptr b (Int64.ofInt (o : Int))) u8Ty (BitVec.ofNat 32 idx).toInt =
      some (.ptr b (Int64.ofInt ((o + idx : Nat) : Int))) := by
    obtain ⟨blk, bs, hb1, _, hhi1, _, _, henc1⟩ := readVal_to_raw (sk := .int .u8) rfl hreadCell
    have hsz1 : bs.length = 1 := by rw [(encodeTyped?_length prog.tags henc1).1]; exact hszU8
    rw [int64_ofNat_toInt hlim, Int.toNat_natCast, hsz1] at hhi1
    rw [hidxToInt]
    unfold evalPtrAdd
    split
    · next hz =>
      have hidx0 : idx = 0 := by simp at hz; omega
      simp [hidx0]
    · simp only [hb1, hszU8, int64_ofNat_toInt (by omega : o < ptrDiffLimit),
        bind, Option.bind_some, pure, Pure.pure]
      have hnew : ((o : Int) + (idx : Int) * max (1 : Int) (1 : Nat)) = ((o + idx : Nat) : Int) := by
        change (o : Int) + (idx : Int) * 1 = _; omega
      rw [hnew]
      have hguard : (0 : Int) ≤ ((o + idx : Nat) : Int) ∧ ((o + idx : Nat) : Int) ≤ (blk.size : Int) := by omega
      simp only [guard, hguard]; rfl
  have hand : applyBinary cfg prog.tags m1 .bitAnd (.int .u8 tv) u8Ty.decay (.int .i32 7#32) (.int .i32) =
      some (.int .i32 (BitVec.ofNat 32 (tv.toNat &&& 7)), .int .i32) := by
    change some (Val.int .i32 (BitVec.ofInt 32 (tv.toNat : Int) &&& 7#32), CTy.int .i32) = _
    congr 2; congr 1
    apply BitVec.eq_of_toNat_eq
    have h7 : (7#32 : BitVec 32).toNat = 7 := rfl
    rw [BitVec.toNat_and, BitVec.ofInt_natCast, BitVec.toNat_ofNat, h7, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : tv.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by have := Nat.and_le_right (n := tv.toNat) (m := 7); omega)]
  have hshlAmt : (BitVec.ofNat 32 (tv.toNat &&& 7)).toInt = ((tv.toNat &&& 7 : Nat) : Int) := by
    have hlt : tv.toNat &&& 7 < 8 := by have := Nat.and_le_right (n := tv.toNat) (m := 7); omega
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hshl : applyBinary cfg prog.tags m1 .shl (.int .i32 1#32) (.int .i32)
      (.int .i32 (BitVec.ofNat 32 (tv.toNat &&& 7))) (.int .i32) =
      some (.int .i32 (BitVec.ofNat 32 (1 <<< (tv.toNat &&& 7))), .int .i32) := by
    have hlt : tv.toNat &&& 7 < 8 := by have := Nat.and_le_right (n := tv.toNat) (m := 7); omega
    have hpow : (2 ^ (tv.toNat &&& 7) : Nat) ≤ 128 := by
      calc 2 ^ (tv.toNat &&& 7) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 128 := by decide
    change (do
      guard (0 ≤ (BitVec.ofNat 32 (tv.toNat &&& 7)).toInt && (BitVec.ofNat 32 (tv.toNat &&& 7)).toInt < (32 : Int))
      guard ((0 : Int) ≤ (1#32 : BitVec 32).toInt)
      let x ← ofIntExact .i32 ((1#32 : BitVec 32).toInt * (2 ^ (BitVec.ofNat 32 (tv.toNat &&& 7)).toInt.toNat : Int))
      some (x, CTy.int .i32)) = _
    rw [hshlAmt]
    have hpowGe : (0 : Int) ≤ ((2 ^ (tv.toNat &&& 7) : Nat) : Int) := Int.natCast_nonneg _
    have hpowLe : ((2 ^ (tv.toNat &&& 7) : Nat) : Int) ≤ 128 := Int.ofNat_le.mpr hpow
    have h1v : (1#32 : BitVec 32).toInt = 1 := rfl
    have hpowI : (2 : Int) ^ (tv.toNat &&& 7) = ((2 ^ (tv.toNat &&& 7) : Nat) : Int) :=
      (Int.natCast_pow 2 _).symm
    have hcond : (decide (0 ≤ ((tv.toNat &&& 7 : Nat) : Int)) && decide (((tv.toNat &&& 7 : Nat) : Int) < (32 : Int))) = true := by
      simp; omega
    have hinR : IntKind.i32.inRange (1 * ((2 ^ (tv.toNat &&& 7) : Nat) : Int)) = true := by
      change (decide ((-2147483648 : Int) ≤ 1 * ((2 ^ (tv.toNat &&& 7) : Nat) : Int)) &&
        decide (1 * ((2 ^ (tv.toNat &&& 7) : Nat) : Int) ≤ 2147483647)) = true
      simp; omega
    have h01 : (0 : Int) ≤ 1 := by omega
    simp only [hcond, h01, guard_true, bind, Option.bind_some, Int.toNat_natCast,
      h1v, hpowI, ofIntExact, hinR, ↓reduceIte, ite_self]
    congr 2; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [Int.one_mul, BitVec.ofInt_natCast]
    simp [Nat.shiftLeft_eq, IntKind.bits]
  have hor : applyBinary cfg prog.tags m1 .bitOr (.int .u8 oldByte) u8Ty.decay
      (.int .i32 (BitVec.ofNat 32 (1 <<< (tv.toNat &&& 7)))) (.int .i32) =
      some (.int .i32 (BitVec.ofNat 32 (oldByte.toNat ||| (1 <<< (tv.toNat &&& 7)))), .int .i32) := by
    have hltO : oldByte.toNat < 256 := oldByte.isLt
    have hltS : 1 <<< (tv.toNat &&& 7) < 256 := by
      have hle : tv.toNat &&& 7 ≤ 7 := Nat.and_le_right (n := tv.toNat) (m := 7)
      rw [Nat.shiftLeft_eq]
      calc 1 * 2 ^ (tv.toNat &&& 7) = 2 ^ (tv.toNat &&& 7) := Nat.one_mul _
        _ ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) hle
        _ < 256 := by decide
    change some (Val.int .i32 (BitVec.ofInt 32 (oldByte.toNat : Int) |||
      BitVec.ofInt 32 (BitVec.ofNat 32 (1 <<< (tv.toNat &&& 7))).toInt), CTy.int .i32) = _
    congr 2; congr 1
    apply BitVec.eq_of_toNat_eq
    have hgeS : (0 : Int) ≤ ((1 <<< (tv.toNat &&& 7) : Nat) : Int) := Int.natCast_nonneg _
    have htoI : (BitVec.ofNat 32 (1 <<< (tv.toNat &&& 7))).toInt = ((1 <<< (tv.toNat &&& 7) : Nat) : Int) := by
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [htoI, BitVec.toNat_or, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : oldByte.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 1 <<< (tv.toNat &&& 7) < 2 ^ 32),
      Nat.mod_eq_of_lt (by
        have h1 : oldByte.toNat < 2 ^ 8 := oldByte.isLt
        have h2 : 1 <<< (tv.toNat &&& 7) < 2 ^ 8 := hltS
        have := Nat.or_lt_two_pow h1 h2; omega)]
  let resByte : BitVec 8 := BitVec.ofNat 8 (oldByte.toNat ||| (1 <<< (tv.toNat &&& 7)))
  have hcastU8 : castVal m1 u8Ty (.int .i32 (BitVec.ofNat 32 (oldByte.toNat ||| (1 <<< (tv.toNat &&& 7))))) =
      some (.int .u8 resByte) := by
    have hltO : oldByte.toNat < 2 ^ 8 := oldByte.isLt
    have hltS : 1 <<< (tv.toNat &&& 7) < 2 ^ 8 := by
      have hle : tv.toNat &&& 7 ≤ 7 := Nat.and_le_right (n := tv.toNat) (m := 7)
      rw [Nat.shiftLeft_eq]
      calc 1 * 2 ^ (tv.toNat &&& 7) = 2 ^ (tv.toNat &&& 7) := Nat.one_mul _
        _ ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) hle
        _ < 2 ^ 8 := by decide
    have hltOr : oldByte.toNat ||| (1 <<< (tv.toNat &&& 7)) < 256 :=
      Nat.or_lt_two_pow hltO hltS
    change some (Val.int .u8 (BitVec.ofInt 8 (BitVec.ofNat 32 (oldByte.toNat ||| (1 <<< (tv.toNat &&& 7)))).toInt)) = _
    congr 2
    apply BitVec.eq_of_toNat_eq
    have htoI : (BitVec.ofNat 32 (oldByte.toNat ||| (1 <<< (tv.toNat &&& 7)))).toInt =
        ((oldByte.toNat ||| (1 <<< (tv.toNat &&& 7)) : Nat) : Int) := by
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [htoI, BitVec.ofInt_natCast]
  have hencRes : encodeTyped? u8Ty (.int .u8 resByte) = some (Mem.encodeInt .u8 resByte) := rfl
  obtain ⟨m2, hwr2, hSt2⟩ := PCMSt.writePointsToRW (hSt.conseq (by pcm_cancel :
    (StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
      (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗ pemp)) ∗
      PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 oldByte) ⊢
    PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 oldByte) ∗
      (StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
       StackSlot prog.tags b2 u8Ty (.int .u8 tv)))) rfl rfl hencRes
  have hwpPlace : writePlace prog.tags m1 b (Int64.ofInt ((o + idx : Nat) : Int)) u8Ty
      (.rval (.int .u8 resByte) u8Ty) = some (.rval (.int .u8 resByte) u8Ty, m2) :=
    writePlace_rval (castVal_int_self m1 u8Ty .u8 rfl resByte) hwr2
  have hlit8 : ofIntCast .i32 8 = .int .i32 8#32 := rfl
  have hlit1 : ofIntCast .i32 1 = .int .i32 1#32 := rfl
  have hlit7 : ofIntCast .i32 7 = .int .i32 7#32 := rfl
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookExt, hreadExt, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookType, hreadType, u8Ty, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure; rw [hlit8]; simp [hdiv]; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_exprPure (by
    change ((evalPtrAdd cfg prog.tags m1 (.ptr b (Int64.ofInt (o : Int))) u8Ty (BitVec.ofNat 32 idx).toInt).bind fun
      | .ptr b' off' => (readPlace prog.tags m1 [] .lval b' off' u8Ty).map fun r => (ExprState.ret r _, m1, [])
      | _ => none) = _
    rw [hevalPtrAdd]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_ -- cast
  refine WP.of_det rfl ?_ -- paren
  refine WP.of_det rfl ?_ -- bitOr
  refine WP.of_det rfl ?_ -- index
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp only [hlookExt, hreadExt, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp only [hlookType, hreadType, u8Ty, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure; rw [hlit8]; simp only [hdiv, Option.map]; rfl) ?_
  refine WP.of_exprPure (by
    change ((evalPtrAdd cfg prog.tags m1 (.ptr b (Int64.ofInt (o : Int))) u8Ty (BitVec.ofNat 32 idx).toInt).bind fun
      | .ptr b' off' => (readPlace prog.tags m1 [] .rval b' off' u8Ty).bind fun r => some (ExprState.ret r _, m1, [])
      | _ => none) = _
    rw [hevalPtrAdd]; dsimp only [Option.bind]
    simp only [readPlace, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some, hreadCell]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF bitOr
  refine WP.of_det rfl ?_ -- paren
  refine WP.of_det rfl ?_ -- shl
  refine WP.of_det rfl ?_ -- lit 1
  refine WP.of_det rfl ?_ -- binLhsF shl
  refine WP.of_det rfl ?_ -- paren
  refine WP.of_det rfl ?_ -- bitAnd
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp only [hlookType, hreadType, u8Ty, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF bitAnd
  refine WP.of_det rfl ?_ -- lit 7
  refine WP.of_exprPure (by unfold stepExprPure; rw [hlit7]; simp only [hand, Option.map]; rfl) ?_
  refine WP.of_exprPure (by unfold stepExprPure; rw [hlit1]; simp only [hshl, Option.map]; rfl) ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hor, Option.map]; rfl) ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hcastU8, Option.map]; rfl) ?_
  refine WP.of_exprPure (stepExprPure_assignEq hwpPlace) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m2]
  have hsFree : PCMSt m2 (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
      StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜Val.void = .void⌝ ∗ PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 resByte))) F := by
    refine hSt2.conseq ?_
    refine (by pcm_cancel :
      PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 resByte) ∗
        (StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
         StackSlot prog.tags b2 u8Ty (.int .u8 tv)) ⊢
      StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
        StackSlot prog.tags b1 (.ptr u8Ty) (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 resByte)).trans ?_
    exact psep_mono_right (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
  have hsPost : PCMSt (m2.freeStack [b2, b1])
      (⌜Val.void = .void⌝ ∗ PointsToRW prog.tags b (o + idx) u8Ty (.int .u8 resByte)) F := by
    refine PCMSt.freeStack_step_slot hsFree (fun h1 => ?_)
    refine PCMSt.freeStack_step_slot h1 (fun h2 => ?_)
    exact PCMSt.freeStack_empty h2
  refine WP.of_det rfl ?_
  exact hk .void (m2.freeStack [b2, b1]) os hsPost trivial

private def optUserSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr optTy, u8Ty]
  retTy := .void
  ghost := Option (BlockId × Nat × BitVec 32 × BitVec 8) × Val × BitVec 8
  pre := fun g args =>
    let (st?, optV, tv) := g
    ⌜args = [optV, .int .u8 tv]⌝ ∗
    match st? with
    | none => ⌜tv.toNat < 10⌝
    | some (b, o, pM, oldB) =>
      ⌜optV = .ptr b (Int64.ofInt (o : Int)) ∧ 10 ≤ tv.toNat ∧
        o + 80 < ptrDiffLimit ∧ o + 124 + tv.toNat / 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags b (o + 80) u32Ty (.int .u32 pM) ∗
      PointsToRW tags b (o + 124 + tv.toNat / 8) u8Ty (.int .u8 oldB)
  post := fun g _ rv =>
    let (st?, _, tv) := g
    ⌜rv = .void⌝ ∗
    match st? with
    | none => pemp
    | some (b, o, pM, oldB) =>
      PointsToRW tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 32)) ∗
      PointsToRW tags b (o + 124 + tv.toNat / 8) u8Ty
        (.int .u8 (BitVec.ofNat 8 (oldB.toNat ||| (1 <<< (tv.toNat &&& 7)))))

private theorem opt_user_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflM : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, u32Ty))
    (hflU : fieldLayout? prog.tags (.structTy "nghttp2_option") "user_recv_ext_types" = some (124, .array u8Ty (some 32)))
    (hsetExtValid : PCMFnValid prog cfg ext n "set_ext_type" (setExtTypeSpec prog.tags))
    (hsetExtLookup : (prog.fnStatics "nghttp2_option_set_user_recv_extension_type" ++ prog.globalEnv).lookup "set_ext_type" = none)
    (hsetExtEnum : enumConst? prog.tags "set_ext_type" = none)
    (hsetExtProto : prog.fnProtos "set_ext_type" = some (.void, [.ptr u8Ty, u8Ty], false)) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_user_recv_extension_type"
      optionTU_fn_nghttp2_option_set_user_recv_extension_type
      (optUserSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "option", ty := .ptr optTy }, { name := "type", ty := u8Ty }]
    .void
    optionTU_fn_nghttp2_option_set_user_recv_extension_type.body
    (optUserSpec prog.tags).pre (optUserSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, optTy, u8Ty]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨st?, optV, tv⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    ParamSlots, optUserSpec] at hSt ⊢
  obtain ⟨hargs, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  subst a1; subst a2
  have hlookType : (("type", b2, u8Ty) :: ("option", b1, .ptr optTy) ::
      (prog.fnStatics "nghttp2_option_set_user_recv_extension_type" ++ prog.globalEnv)).lookup "type" =
      some (b2, u8Ty) := by simp [List.lookup]
  have hlookOpt : (("type", b2, u8Ty) :: ("option", b1, .ptr optTy) ::
      (prog.fnStatics "nghttp2_option_set_user_recv_extension_type" ++ prog.globalEnv)).lookup "option" =
      some (b1, .ptr optTy) := by simp [List.lookup]
  have hlookSetExt : (("type", b2, u8Ty) :: ("option", b1, .ptr optTy) ::
      (prog.fnStatics "nghttp2_option_set_user_recv_extension_type" ++ prog.globalEnv)).lookup "set_ext_type" =
      none := by simpa [List.lookup] using hsetExtLookup
  have hreadType := PCMSt.read_stackSlot rfl (hSt.conseq (by
    refine (psep_mono_left (psep_mono_right (psep_emp_right _).mp)).trans ?_
    refine (psep_mono_left (psep_comm _ _).mp).trans (psep_assoc _ _ _).mp))
  have htvLt : tv.toNat < 256 := tv.isLt
  have hltEval : applyBinary cfg prog.tags m1 .lt (.int .u8 tv) u8Ty.decay (.int .i32 10#32) (.int .i32) =
      some (.int .i32 (if tv.toNat < 10 then 1#32 else 0#32), .int .i32) := by
    change some (Val.int .i32 (if decide ((BitVec.ofInt 32 (tv.toNat : Int)).toInt < 10) = true then 1#32 else 0#32), CTy.int .i32) = _
    have h1 : (BitVec.ofInt 32 (tv.toNat : Int)).toInt = (tv.toNat : Int) := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [h1]
    by_cases h : tv.toNat < 10
    · simp [h, show (tv.toNat : Int) < 10 by omega]
    · simp [h, show ¬ (tv.toNat : Int) < 10 by omega]
  have hlit10 : ofIntCast .i32 10 = .int .i32 10#32 := rfl
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookType, hreadType, u8Ty, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure; rw [hlit10]; simp [hltEval]; exact ⟨rfl, rfl, rfl⟩) ?_
  cases st? with
  | none =>
    obtain ⟨hlt10, hSt⟩ := (hSt.conseq (psep_comm _ _).mp).elim_pure_left
    simp only [hlt10, ↓reduceIte]
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    simp only [freeStack_nil]
    have hsFree : PCMSt m1 (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
        StackSlot prog.tags b1 (.ptr optTy) optV ∗ (⌜Val.void = .void⌝ ∗ pemp)) F := by
      refine hSt.conseq ?_
      refine (by pcm_cancel :
        StackSlot prog.tags b1 (.ptr optTy) optV ∗ (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗ pemp) ⊢
        StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗ StackSlot prog.tags b1 (.ptr optTy) optV ∗ pemp).trans ?_
      exact psep_mono_right (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
    have hsPost : PCMSt (m1.freeStack [b2, b1]) (⌜Val.void = .void⌝ ∗ pemp) F := by
      refine PCMSt.freeStack_step_slot hsFree (fun h1 => ?_)
      refine PCMSt.freeStack_step_slot h1 (fun h2 => ?_)
      exact PCMSt.freeStack_empty h2
    exact hk .void (m1.freeStack [b2, b1]) os hsPost trivial
  | some st =>
    rcases st with ⟨b, o, pM, oldB⟩
    obtain ⟨⟨rfl, hge10, hlimM, hlimU⟩, hSt⟩ := hSt.elim_pure_sep_right
    have hnotLt : ¬ tv.toNat < 10 := by omega
    simp only [hnotLt, ↓reduceIte]
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine wp_opt_orEq_u32 (mask := 32) hlookOpt hflM hlimM (by decide) (hSt.conseq (by pcm_cancel :
      (StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗ pemp)) ∗
        PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 pM) ∗
        PointsToRW prog.tags b (o + 124 + tv.toNat / 8) u8Ty (.int .u8 oldB) ⊢
      StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 pM) ∗
        (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
         PointsToRW prog.tags b (o + 124 + tv.toNat / 8) u8Ty (.int .u8 oldB)))) (fun m2 hSt2 => ?_)
    refine WP.of_det rfl ?_
    have hflU' : fieldLayout? prog.tags optTy "user_recv_ext_types" = some (124, .array u8Ty (some 32)) := by
      simpa [fieldLayout?, CTy.unqual, optTy] using hflU
    have hreadOpt2 := PCMSt.read_stackSlot rfl hSt2
    have hreadType2 := PCMSt.read_stackSlot rfl (hSt2.conseq (by pcm_cancel :
      StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 32)) ∗
        StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
        PointsToRW prog.tags b (o + 124 + tv.toNat / 8) u8Ty (.int .u8 oldB) ⊢
      StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
        (StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
         PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 32)) ∗
         PointsToRW prog.tags b (o + 124 + tv.toNat / 8) u8Ty (.int .u8 oldB))))
    have hadd124 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (124 : Nat)) = Int64.ofInt ((o + 124 : Nat) : Int) := by
      rw [int64_ofNat_toInt (by omega : o < ptrDiffLimit)]; exact congrArg Int64.ofInt (by omega)
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by unfold stepExprPure; simp [hlookSetExt, hsetExtEnum, hsetExtProto]; exact ⟨rfl, rfl, rfl⟩) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookOpt, hreadOpt2, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
    refine WP.of_exprPure (by
      change ((fieldLayout? prog.tags optTy "user_recv_ext_types").bind fun p =>
        (readPlace prog.tags m2 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + p.1)) p.2).bind fun r =>
          some (ExprState.ret r _, m2, [])) = _
      rw [hflU']; dsimp only [Option.bind]; rw [hadd124]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by unfold stepExprPure readPlace; simp only [hlookType, hreadType2, u8Ty, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    have h1c : castVal m2 (.ptr u8Ty) (.ptr b (Int64.ofInt ((o + 124 : Nat) : Int))) =
        some (.ptr b (Int64.ofInt ((o + 124 : Nat) : Int))) := rfl
    have h2c := castVal_int_self m2 u8Ty .u8 rfl tv
    have hcoCall : coerceCallArgs m2 [.ptr u8Ty, u8Ty] false
        [(.ptr b (Int64.ofInt ((o + 124 : Nat) : Int)), (CTy.array u8Ty (some 32)).decay), (.int .u8 tv, u8Ty.decay)] =
        some [.ptr b (Int64.ofInt ((o + 124 : Nat) : Int)), .int .u8 tv] := by
      simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        List.reverse, List.reverseAux, bind, Option.bind_some, h1c, h2c, pure, Pure.pure]
    have hStCall : PCMSt m2 ((setExtTypeSpec prog.tags).pre (b, o + 124, tv, oldB)
          [.ptr b (Int64.ofInt ((o + 124 : Nat) : Int)), .int .u8 tv] ∗
        (StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
         StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
         PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 32)))) F := by
      refine hSt2.conseq ?_
      simp only [setExtTypeSpec]
      refine (by pcm_cancel :
        StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 32)) ∗
          StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
          PointsToRW prog.tags b (o + 124 + tv.toNat / 8) u8Ty (.int .u8 oldB) ⊢
        PointsToRW prog.tags b (o + 124 + tv.toNat / 8) u8Ty (.int .u8 oldB) ∗
          (StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
           StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
           PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 32)))).trans ?_
      exact psep_mono_left (psep_pure_intro_left ⟨trivial, hlimU⟩ (Entails.refl _))
    refine WP.call (b, o + 124, tv, oldB) rfl hsetExtValid rfl hcoCall hStCall trivial ?_
    intro rvC m3 os3 hSt3 _
    simp only [setExtTypeSpec] at hSt3
    obtain ⟨rfl, hSt3⟩ := (PCMSt.conseq hSt3 (psep_assoc _ _ _).mp).elim_pure_left
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    rw [freeStack_nil m3]
    have hsFree : PCMSt m3 (StackSlot prog.tags b2 u8Ty (.int .u8 tv) ∗
        StackSlot prog.tags b1 (.ptr optTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜Val.void = .void⌝ ∗
          PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 32)) ∗
          PointsToRW prog.tags b (o + 124 + tv.toNat / 8) u8Ty
            (.int .u8 (BitVec.ofNat 8 (oldB.toNat ||| (1 <<< (tv.toNat &&& 7))))))) F :=
      hSt3.conseq (by pcm_cancel)
    have hsPost : PCMSt (m3.freeStack [b2, b1])
        (⌜Val.void = .void⌝ ∗
          PointsToRW prog.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 32)) ∗
          PointsToRW prog.tags b (o + 124 + tv.toNat / 8) u8Ty
            (.int .u8 (BitVec.ofNat 8 (oldB.toNat ||| (1 <<< (tv.toNat &&& 7)))))) F := by
      refine PCMSt.freeStack_step_slot hsFree (fun h1 => ?_)
      refine PCMSt.freeStack_step_slot h1 (fun h2 => ?_)
      exact PCMSt.freeStack_empty h2
    refine WP.of_det rfl ?_
    exact hk .void (m3.freeStack [b2, b1]) os3 hsPost trivial

private theorem enumConst_setExt : enumConst? linked.tags "set_ext_type" = none := by
  rw [enumConst_eq_aux]; rfl

private theorem opt_user_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {optV : Val} {tv : BitVec 8}
    (hoptTy : ValHasCTy (.ptr optTy) optV)
    (hpre : OptUserPre prog.tags (LibGlobals os0.errnoBlk m0) m optV (UInt8.ofBitVec tv)) :
    ∃ s, callState prog env m os "nghttp2_option_set_user_recv_extension_type" [optV, .int .u8 tv] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy .void rv ∧
        (match rv with
         | .void =>
           (UInt8.ofBitVec tv < 10) ∨ FieldInit prog.tags m' optV "nghttp2_option" "opt_set_mask"
         | _ => False) ∧
        FramePreserved m m' (writes [optV]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  have hoptShape : optV = .null ∨ ∃ b off, optV = .ptr b off := by
    simpa [ValHasCTy, CTy.unqual] using hoptTy
  have hfnSetExt : linked.fns "set_ext_type" = some optionTU_fn_set_ext_type := rfl
  have hfnUser : linked.fns "nghttp2_option_set_user_recv_extension_type" =
      some optionTU_fn_nghttp2_option_set_user_recv_extension_type := rfl
  have hprotoUser : linked.fnProtos "nghttp2_option_set_user_recv_extension_type" =
      some (.void, [.ptr optTy, u8Ty], false) := rfl
  have hsetExtValid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "set_ext_type" (setExtTypeSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfnSetExt ⟨rfl, rfl, rfl⟩ (fun i => set_ext_type_body (n := i)) n
  have huserValid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n
      "nghttp2_option_set_user_recv_extension_type" (optUserSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfnUser ⟨rfl, rfl, rfl⟩
      (fun i => opt_user_body opt_mask_fl opt_user_ext_fl (hsetExtValid i) rfl enumConst_setExt rfl) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_option_set_user_recv_extension_type" [optV, .int .u8 tv] = some s := by
    unfold callState; rw [hprotoUser]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_option_set_user_recv_extension_type"
      (.fnPtr .void [.ptr optTy, u8Ty] false) [(optV, .void), (.int .u8 tv, .void)] [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcall; rw [hprotoUser] at hcall; injection hcall with hs; subst hs
    rcases hoptShape with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hco : coerceCallArgs m [.ptr optTy, u8Ty] false [(optV, .void), (.int .u8 tv, .void)] = some [optV, .int .u8 tv] := by
    have h1c : castVal m (.ptr optTy) optV = some optV := by
      rcases hoptShape with rfl | ⟨_, _, rfl⟩ <;> rfl
    have h2c := castVal_int_self m u8Ty .u8 rfl tv
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1c, h2c, pure, Pure.pure]
  have hctSetExt : CalleeTerminates linked strict Libc.ExtStep "set_ext_type" :=
    calleeTerminates_internal (fun _ => false) hfnSetExt rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  have mkTerm : Safe linked strict Libc.ExtStep s → TerminatesSafely linked strict Libc.ExtStep s :=
    fun hsafe => terminatesSafely_of_safe_call (fun g => g == "set_ext_type") hd hfnUser rfl
      (fun p hp => by simp [optionTU_fn_nghttp2_option_set_user_recv_extension_type] at hp; rcases hp with rfl | rfl <;> rfl)
      (fun sym hsym => by simp at hsym; subst hsym; rfl)
      (fun g hg => by simp at hg; subst hg; exact enumConst_setExt)
      (fun g hg => by simp at hg; subst hg; exact hctSetExt) hsafe
  by_cases hlt10 : tv.toNat < 10
  · have hsEmpty : PCMSt m pemp (frameHalfPCM m (writes [])) :=
      ⟨Heaplet.empty, rfl, Heaplet.compat_empty_left _, by
        rw [Heaplet.op_empty_left]; exact validIn_frameHalfPCM m (writes [])⟩
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ rv = .void) := by
      intro n
      have hpreSt : PCMSt m ((optUserSpec linked.tags).pre (none, optV, tv)
          [optV, .int .u8 tv]) (frameHalfPCM m (writes [])) := by
        show PCMSt m (⌜[optV, .int .u8 tv] = [optV, .int .u8 tv]⌝ ∗
          ⌜tv.toNat < 10⌝) (frameHalfPCM m (writes []))
        exact ((hsEmpty.intro_pure_left hlt10).conseq (psep_emp_right _).mp).intro_pure_left rfl
      refine wp_of_callState_void hd (huserValid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨_, hsE⟩ := hsPost.elim_pure_left
      exact ⟨hsE, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    refine ⟨hsafe, mkTerm hsafe, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, rfl, hfr0⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hltU8 : UInt8.ofBitVec tv < 10 := by
      change (UInt8.ofBitVec tv).toNat < (10 : UInt8).toNat
      simpa [UInt8.toNat] using hlt10
    exact ⟨rfl, Or.inl hltU8,
      ⟨fun k h1 _ => hfr0.1 k h1 (by simp [writes]),
       fun k h1 h2 h3 _ => hfr0.2 k h1 h2 h3 (by simp [writes])⟩,
      globalsKept_of_framePreserved_empty kept hfr0⟩
  · have hge10 : 10 ≤ tv.toNat := by omega
    rcases hpre with hltPre | ⟨⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩, hinitM,
        b', off', foffU, ftyU, heqP, hflU, hreadU⟩
    · exact absurd (by simpa [UInt8.toNat] using hltPre) hlt10
    injection heqP with hbEq hoffEqP; subst b'; subst off'
    rw [opt_user_ext_fl, Option.some.injEq, Prod.mk.injEq] at hflU
    obtain ⟨rfl, rfl⟩ := hflU
    have hszM : sizeofTy linked.tags u32Ty = 4 := sizeofTy_scalar linked.tags (sk := .int .u32) rfl
    have halM : alignofTy linked.tags u32Ty = 4 := alignofTy_scalar linked.tags (sk := .int .u32) rfl
    have hszU8 : sizeofTy linked.tags u8Ty = 1 := sizeofTy_scalar linked.tags (sk := .int .u8) rfl
    have halU8 : alignofTy linked.tags u8Ty = 1 := alignofTy_scalar linked.tags (sk := .int .u8) rfl
    obtain ⟨hlo, hhiM, hlimM, halM'⟩ := field_align_bounds_of_structCell hin hal opt_mask_fl
      (by rw [opt_size, hszM]; decide) (by rw [opt_align, halM]; decide) (by rw [halM]; decide)
    obtain ⟨pM, hpM⟩ := unpack_opt_u32 hlo opt_mask_fl hinitM
    let o := off.toInt.toNat
    let idx := tv.toNat / 8
    have htvLt : tv.toNat < 256 := tv.isLt
    have hidxLt : idx < 32 := by omega
    have hoffEq : Int64.ofInt (o : Int) = off := int64_ofInt_toInt_toNat hlo
    obtain ⟨_, hhiStruct⟩ := inBounds_iff.mp hin
    rw [opt_size] at hhiStruct
    have hhiU : o + 124 + idx + 1 ≤ blk.size := by omega
    have hlimM0 : o + 80 < ptrDiffLimit := by rw [hszM] at hlimM; omega
    have hlimU : o + 124 + idx < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
    -- Extract the concrete `oldB : BitVec 8` from `Readable m (b, off + 124 + idx) 1`
    obtain ⟨b2, off2, blk2, heq2, hb2, hin2, hinit2⟩ := hreadU
    injection heq2 with hb2Eq hoff2Eq; subst b2
    rw [hb, Option.some.injEq] at hb2; subst blk2
    have hoff2Nat : off2.toInt.toNat = o + 124 + idx := by
      subst hoff2Eq
      have heqI : off.toInt + (124 : Nat) + ((UInt8.ofBitVec tv).toNat : Int) / 8 =
          ((o + 124 + idx : Nat) : Int) := by
        have hdiv : ((tv.toNat : Int) / 8) = ((idx : Nat) : Int) := by
          simp [idx]
        simp only [UInt8.toNat]
        rw [hdiv]
        have hoE : (o : Int) = off.toInt := Int.toNat_of_nonneg hlo
        omega
      rw [heqI, int64_ofNat_toInt hlimU]; exact Int.toNat_natCast _
    have hbyte0 : ∃ oldB : UInt8, blk.bytes (o + 124 + idx) = .byte oldB := by
      have h0 := hinit2 0 (by omega)
      rw [hoff2Nat, Nat.add_zero] at h0
      cases hb0 : blk.bytes (o + 124 + idx) with
      | byte w => exact ⟨w, rfl⟩
      | undef => rw [hb0] at h0; obtain ⟨_, hc⟩ := h0; cases hc
      | ptrFrag _ _ _ => rw [hb0] at h0; obtain ⟨_, hc⟩ := h0; cases hc
      | fnFrag _ _ => rw [hb0] at h0; obtain ⟨_, hc⟩ := h0; cases hc
    obtain ⟨oldW, hbyte0⟩ := hbyte0
    let oldB : BitVec 8 := oldW.toBitVec
    have hreadU8 : Sem.readVal linked.tags m b (Int64.ofInt ((o + 124 + idx : Nat) : Int)) u8Ty =
        some (.int .u8 oldB) := by
      have htoI := int64_ofNat_toInt hlimU
      have htoN : (Int64.ofInt ((o + 124 + idx : Nat) : Int)).toInt.toNat = o + 124 + idx := by
        rw [htoI]; exact Int.toNat_natCast _
      have hinU : Mem.inBounds blk (Int64.ofInt ((o + 124 + idx : Nat) : Int)) 1 = true := by
        unfold Mem.inBounds; rw [htoI, Int.toNat_natCast]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Int.natCast_nonneg _, hhiU⟩
      have halU : Mem.isAligned blk (Int64.ofInt ((o + 124 + idx : Nat) : Int)) 1 = true := by
        unfold Mem.isAligned; rw [htoI, Int.toNat_natCast]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.mod_one]
        exact ⟨⟨Int.natCast_nonneg _, by omega⟩, trivial⟩
      have hrbU : m.readBytes b (Int64.ofInt ((o + 124 + idx : Nat) : Int)) 1 = some [.byte oldW] := by
        unfold Mem.readBytes
        simp only [bind, Option.bind, hb, hinU, guard_true, htoN, List.range, List.range.loop,
          List.map_cons, List.map_nil, Nat.add_zero, hbyte0, pure, Pure.pure]
      unfold Sem.readVal
      simp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, IntKind.bits,
        bind, Option.bind, hb, halU, guard_true, hrbU, Mem.decodeInt, Mem.decodeInt.go,
        beq_self_eq_true, List.length_cons, List.length_nil, pure, Pure.pure,
        Option.some.injEq]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [oldB, UInt8.toNat_toBitVec]
    have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
    have hpd : rangesPairwiseDisjoint
        [(o + 80, sizeofTy linked.tags u32Ty), (o + 124 + idx, sizeofTy linked.tags u8Ty)] := by
      rw [hszM, hszU8]; refine ⟨?_, (fun _ h => by cases h), trivial⟩; intro r hr; simp at hr; subst hr; exact Or.inl (by omega)
    have hsInit : PCMSt m (PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 pM) ∗
        PointsToRW linked.tags b (o + 124 + idx) u8Ty (.int .u8 oldB))
        (frameHalfPCM m (writes [.ptr b off])) := by
      have hs := of_frameHalf_disjoint_slices (q := Frac.full) hb (Or.inr hall)
        [(o + 80, sizeofTy linked.tags u32Ty), (o + 124 + idx, sizeofTy linked.tags u8Ty)] hpd
        (fun p hp => by simp at hp; rcases hp with rfl | rfl; exact hhiM; rw [hszU8]; exact hhiU)
      refine hs.conseq ?_
      unfold slicesProp
      have hdup := duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk))
      have h1 := raw_pointsToRW_of_readVal (sk := .int .u32) rfl hb hrw hlimM0 halM' hhiM hpM
      have h2 := raw_pointsToRW_of_readVal (sk := .int .u8) rfl hb hrw hlimU (by rw [halU8]; exact Nat.mod_one _) (by rw [hszU8]; exact hhiU) hreadU8
      refine (psep_mono hdup (psep_mono_right (psep_emp_right _).mp)).trans ?_
      refine (by pcm_cancel :
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
          (PointsToRaw b (o + 80) Frac.full (blkSlice blk (o + 80) (sizeofTy linked.tags u32Ty)) ∗
           PointsToRaw b (o + 124 + idx) Frac.full (blkSlice blk (o + 124 + idx) (sizeofTy linked.tags u8Ty))) ⊢
        (BlockInfo b (BlockMeta.ofBlock blk) ∗
          PointsToRaw b (o + 80) Frac.full (blkSlice blk (o + 80) (sizeofTy linked.tags u32Ty))) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗
          PointsToRaw b (o + 124 + idx) Frac.full (blkSlice blk (o + 124 + idx) (sizeofTy linked.tags u8Ty)))).trans ?_
      exact psep_mono h1 h2
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 (pM ||| BitVec.ofNat 32 32)) ∗
          PointsToRW linked.tags b (o + 124 + idx) u8Ty
            (.int .u8 (BitVec.ofNat 8 (oldB.toNat ||| (1 <<< (tv.toNat &&& 7))))))
          (frameHalfPCM m (writes [.ptr b off])) ∧ rv = .void) := by
      intro n
      have hpreSt : PCMSt m ((optUserSpec linked.tags).pre (some (b, o, pM, oldB), .ptr b off, tv)
          [.ptr b off, .int .u8 tv]) (frameHalfPCM m (writes [.ptr b off])) := by
        show PCMSt m (⌜[Val.ptr b off, Val.int .u8 tv] = [Val.ptr b off, Val.int .u8 tv]⌝ ∗
          ⌜Val.ptr b off = Val.ptr b (Int64.ofInt (o : Int)) ∧ 10 ≤ tv.toNat ∧
            o + 80 < ptrDiffLimit ∧ o + 124 + tv.toNat / 8 < ptrDiffLimit⌝ ∗
          PointsToRW linked.tags b (o + 80) u32Ty (.int .u32 pM) ∗
          PointsToRW linked.tags b (o + 124 + tv.toNat / 8) u8Ty (.int .u8 oldB))
          (frameHalfPCM m (writes [.ptr b off]))
        exact (hsInit.intro_pure_left ⟨congrArg (Val.ptr b) hoffEq.symm, hge10, hlimM0, hlimU⟩).intro_pure_left rfl
      refine wp_of_callState_void hd (huserValid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨_, hsFields⟩ := hsPost.elim_pure_left
      exact ⟨hsFields, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    refine ⟨hsafe, mkTerm hsafe, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsFields, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hM := readField_of_pointsToRW opt_mask_fl hlo hsFields
    exact ⟨rfl, Or.inr (by unfold FieldInit; rw [hM]; rfl), hfr,
      globalsKept_of_framePreserved_writes kept hdisj hfr⟩

/-! ## 6. Full `Goal.safety` Dispatch (`option_calls`) for All 21 Public APIs -/

theorem option_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Nghttp2.Lib.Option.optionTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  have hlink := init_linked hi
  simp only [optionTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. nghttp2_option_new
    dsimp only [nghttp2_option_new_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨pVal, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcs, hs, ht, hp⟩ := alloc_out_call_ok hi (fnName := "nghttp2_option_new")
      (tag := "nghttp2_option") (pName := "option_ptr") (sz := 160) kept os
      (by rw [hlink.1]; rfl) (by rw [hlink.1]; rfl) rfl
      (by rw [hlink.1]; exact opt_size) (by rw [hlink.1]; exact opt_size_typedef)
      (by decide) (by decide) (by decide) (by decide) hpre
    exact ⟨s, hcs, hs, ht, fun rv m' os' hst =>
      let ⟨h1, h2, h3, h4⟩ := hp rv m' os' hst
      ⟨(fun h => absurd h (by decide)), h1, h2, h3, h4⟩⟩
  · -- 2. nghttp2_option_del
    dsimp only [nghttp2_option_del_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨pVal, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcs, hs, ht, hp⟩ := free_del_call_ok hi (fnName := "nghttp2_option_del")
      (tag := "nghttp2_option") (pName := "option") kept os
      (by rw [hlink.1]; rfl) (by rw [hlink.1]; rfl) rfl (by decide) hpre
    exact ⟨s, hcs, hs, ht, fun rv m' os' hst =>
      let ⟨h1, h2, h3, h4⟩ := hp rv m' os' hst
      ⟨(fun h => absurd h (by decide)), h1, h2, h3, h4⟩⟩
  · -- 3. nghttp2_option_set_no_auto_window_update
    dsimp only [nghttp2_option_set_no_auto_window_update_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .i32 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 96) (fsz := 4) (fal := 4) (mask := 1) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 14) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 4. nghttp2_option_set_peer_max_concurrent_streams
    dsimp only [nghttp2_option_set_peer_max_concurrent_streams_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .u32 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 84) (fsz := 4) (fal := 4) (mask := 2) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 11) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 5. nghttp2_option_set_no_recv_client_magic
    dsimp only [nghttp2_option_set_no_recv_client_magic_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .i32 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 100) (fsz := 4) (fal := 4) (mask := 4) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 15) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 6. nghttp2_option_set_no_http_messaging
    dsimp only [nghttp2_option_set_no_http_messaging_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .i32 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 104) (fsz := 4) (fal := 4) (mask := 8) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 16) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 7. nghttp2_option_set_max_reserved_remote_streams
    dsimp only [nghttp2_option_set_max_reserved_remote_streams_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .u32 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 88) (fsz := 4) (fal := 4) (mask := 16) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 12) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 8. nghttp2_option_set_user_recv_extension_type
    dsimp only [nghttp2_option_set_user_recv_extension_type_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨tyV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨tv, rfl⟩ : ∃ bv, tyV = .int .u8 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨s, hcs, hs, ht, hp⟩ := opt_user_call_ok hi kept os (hty _ _ (List.Mem.head _)) hpre
    exact ⟨s, hcs, hs, ht, fun rv m' os' hst =>
      let ⟨h1, h2, h3, h4⟩ := hp rv m' os' hst
      ⟨(fun h => absurd h (by decide)), h1, h2, h3, h4⟩⟩
  · -- 9. nghttp2_option_set_builtin_recv_extension_type
    dsimp only [nghttp2_option_set_builtin_recv_extension_type_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨tyV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨tv, rfl⟩ : ∃ bv, tyV = .int .u8 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨s, hcs, hs, ht, hp⟩ := opt_builtin_call_ok hi kept os (hty _ _ (List.Mem.head _)) hpre
    exact ⟨s, hcs, hs, ht, fun rv m' os' hst =>
      let ⟨h1, h2, h3, h4⟩ := hp rv m' os' hst
      ⟨(fun h => absurd h (by decide)), h1, h2, h3, h4⟩⟩
  · -- 10. nghttp2_option_set_no_auto_ping_ack
    dsimp only [nghttp2_option_set_no_auto_ping_ack_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .i32 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 108) (fsz := 4) (fal := 4) (mask := 64) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 17) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 11. nghttp2_option_set_max_send_header_block_length
    dsimp only [nghttp2_option_set_max_send_header_block_length_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .u64 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 32) (fsz := 8) (fal := 8) (mask := 256) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 4) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 12. nghttp2_option_set_max_deflate_dynamic_table_size
    dsimp only [nghttp2_option_set_max_deflate_dynamic_table_size_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .u64 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 40) (fsz := 8) (fal := 8) (mask := 512) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 5) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 13. nghttp2_option_set_no_closed_streams
    dsimp only [nghttp2_option_set_no_closed_streams_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .i32 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 112) (fsz := 4) (fal := 4) (mask := 1024) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 18) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 14. nghttp2_option_set_max_outbound_ack
    dsimp only [nghttp2_option_set_max_outbound_ack_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .u64 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 48) (fsz := 8) (fal := 8) (mask := 2048) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 6) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 15. nghttp2_option_set_max_settings
    dsimp only [nghttp2_option_set_max_settings_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .u64 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 56) (fsz := 8) (fal := 8) (mask := 4096) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 7) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 16. nghttp2_option_set_server_fallback_rfc7540_priorities
    dsimp only [nghttp2_option_set_server_fallback_rfc7540_priorities_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .i32 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 116) (fsz := 4) (fal := 4) (mask := 8192) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 19) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 17. nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation
    dsimp only [nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .i32 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 120) (fsz := 4) (fal := 4) (mask := 16384) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 20) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 18. nghttp2_option_set_stream_reset_rate_limit
    dsimp only [nghttp2_option_set_stream_reset_rate_limit_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨bV, _ | ⟨rV, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨bv1, rfl⟩ : ∃ bv, bV = .int .u64 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨bv2, rfl⟩ : ∃ bv, rV = .int .u64 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    exact opt_set2_call_ok hi (foff1 := 0) (foff2 := 8) (mask := 32768) kept os
      rfl rfl (opt_fl_of_idx (fidx := 0) (by decide +kernel) rfl rfl) (opt_fl_of_idx (fidx := 1) (by decide +kernel) rfl rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 19. nghttp2_option_set_max_continuations
    dsimp only [nghttp2_option_set_max_continuations_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .u64 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 64) (fsz := 8) (fal := 8) (mask := 65536) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 8) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 20. nghttp2_option_set_glitch_rate_limit
    dsimp only [nghttp2_option_set_glitch_rate_limit_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨bV, _ | ⟨rV, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨bv1, rfl⟩ : ∃ bv, bV = .int .u64 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨bv2, rfl⟩ : ∃ bv, rV = .int .u64 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    exact opt_set2_call_ok hi (foff1 := 16) (foff2 := 24) (mask := 131072) kept os
      rfl rfl (opt_fl_of_idx (fidx := 2) (by decide +kernel) rfl rfl) (opt_fl_of_idx (fidx := 3) (by decide +kernel) rfl rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre
  · -- 21. nghttp2_option_set_max_outbound_queue_size
    dsimp only [nghttp2_option_set_max_outbound_queue_size_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨optV, _ | ⟨valV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ : ∃ bv, valV = .int .u64 bv := by simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    exact opt_set1_call_ok hi (foff := 72) (fsz := 8) (fal := 8) (mask := 262144) kept os
      rfl rfl rfl rfl (opt_fl_of_idx (fidx := 9) (by decide +kernel) rfl rfl) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpre

end Nghttp2.Proof.Option
