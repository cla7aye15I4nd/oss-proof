import Nghttp3.Proof.PCMHelpers
import Nghttp3.Proof.LoopFreeTerm
import SepLogic.PCM.AutoPCM

/-!
# Full `SepLogic.PCM` + `AutoPCM` Verification of `lib/nghttp3_settings.c`

Proves **all 5 functions** of `lib/nghttp3_settings.c` against arbitrary-offset, byte-granular
`SepLogic.PCM` specifications and wires the public API `nghttp3_settings_default_versioned`
into `Nghttp3.Spec.Goal.safety`:

1. `nghttp3_settingslen_version` (exact ABI byte lengths `34` / `48` / `64` / `72` for V1..V4)
2. `nghttp3_settings_default_versioned` (public API: `memset(0)` + versioned field defaults)
3. `settings_copy` (static helper: V1..V3 `memcpy`)
4. `nghttp3_settings_convert_to_latest` (V4 passthrough + V1..V3 default-fill & copy upgrade)
5. `nghttp3_settings_convert_to_old` (V1..V3 downgrade copy)
-/

namespace Nghttp3.Proof.Settings

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM
open Nghttp3.Spec Nghttp3.Lib.Settings Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.LoopFreeTerm

private abbrev sizeTy := CTy.typedef "size_t" (.int .u64)

/-! ## 1. Exact Versioned Default Byte Layout & PCM Helpers -/

def maxFieldBytes : List MemByte := Mem.encodeInt .u64 ((1#64 <<< 62) - 1#64)
def dtableBytes : List MemByte := Mem.encodeInt .u64 4096#64
def burstBytes : List MemByte := Mem.encodeInt .u64 1000#64
def rateBytes : List MemByte := Mem.encodeInt .u64 33#64
def zeroBytes (k : Nat) : List MemByte := List.replicate k (.byte 0)

def settingsDefaultBytes : Int → List MemByte
  | 1 => maxFieldBytes ++ zeroBytes 8 ++ dtableBytes ++ zeroBytes 10
  | 2 => maxFieldBytes ++ zeroBytes 8 ++ dtableBytes ++ zeroBytes 24
  | 3 => maxFieldBytes ++ zeroBytes 8 ++ dtableBytes ++ zeroBytes 24 ++ burstBytes ++ rateBytes
  | 4 => maxFieldBytes ++ zeroBytes 8 ++ dtableBytes ++ zeroBytes 24 ++ burstBytes ++ rateBytes ++ zeroBytes 8
  | _ => []

private theorem settingsDefaultBytes_len (v : Int) :
    (settingsDefaultBytes v).length = settingsLen v := by
  unfold settingsDefaultBytes settingsLen
  split <;> try decide
  split <;> first | contradiction | rfl

private theorem wp_switch_drop {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {bv : BitVec IntKind.i32.bits} {ss : List CStmt} (idx : Nat) {mods : ModSet} {env : Env}
    {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (ht : findSwitchTarget bv.toInt (.block ss) = some (.block (.nop :: ss.drop idx)))
    (hk : WP prog cfg ext n (.running (.stmt (.block (.nop :: ss.drop idx))) env blks m os (.switchCont k)) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.int .i32 bv) (.int .i32)) []) (.switchScrut (.block ss)) mods) env blks m os k) Φ :=
  WP.of_det (by unfold stepDet valAsInt?; simp only [Option.bind, Option.map, IntKind.signed, ↓reduceIte, ht]) hk

private theorem castVal_u64_id (m : Mem) (ty : CTy) (hu : ty.unqual = .int .u64) (v : BitVec 64) :
    castVal m ty (.int .u64 v) = some (.int .u64 v) := by
  unfold castVal; rw [hu]
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, IntKind.signed, ofIntCast, Bool.false_eq_true,
    ↓reduceIte, Option.some.injEq]
  congr 1; apply BitVec.eq_of_toNat_eq
  simp [IntKind.bits]

private theorem castVal_i32_to_u64 (m : Mem) (ty : CTy) (hu : ty.unqual = .int .u64) (k : Nat) (hk : k < 2 ^ 31) :
    castVal m ty (.int .i32 (BitVec.ofInt 32 k)) = some (.int .u64 (BitVec.ofNat 64 k)) := by
  unfold castVal; rw [hu]
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, IntKind.signed, ofIntCast, Bool.false_eq_true,
    ↓reduceIte, Option.some.injEq, IntKind.bits]
  have hto : (BitVec.ofInt 32 (k : Int)).toInt = (k : Int) := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  rw [hto]
  congr 1

private theorem pointsToRaw_to_pointsToAny_u64 {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {bs : List MemByte}
    (hrw : bm.perm = .rw) (hal : (bm.baseAddr.toNat + o) % 8 = 0) (hsz : o + 8 ≤ bm.size)
    (hlen : bs.length = 8) :
    BlockInfo b bm ∗ PointsToRaw b o Frac.full bs ⊢
      BlockInfo b bm ∗ PointsToAny tags b o (.int .u64) := by
  have hdup : BlockInfo b bm ⊢ BlockInfo b bm ∗ BlockInfo b bm := duplicable_dup (BlockInfo b bm)
  have hsz8 : sizeofTy tags (.int .u64) = 8 := by simp [sizeofTy, IntKind.bytes, IntKind.bits]
  have hal8 : alignofTy tags (.int .u64) = 8 := by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits]
  have hU : PointsToRaw b o Frac.full bs ⊢ Uninit b o (sizeofTy tags (.int .u64)) :=
    pexists_intro bs (psep_pure_intro_left (by rw [hsz8]; exact hlen) (Entails.refl _))
  have h1 : BlockInfo b bm ∗ PointsToRaw b o Frac.full bs ⊢
      BlockInfo b bm ∗ (BlockInfo b bm ∗ Uninit b o (sizeofTy tags (.int .u64))) :=
    (psep_mono hdup hU).trans (psep_assoc _ _ _).mp
  refine h1.trans (psep_mono_right ?_)
  exact pexists_intro bm (psep_pure_intro_left ⟨hrw, by rw [hal8]; exact hal, by rw [hsz8]; exact hsz⟩ (Entails.refl _))

private theorem PCMSt.pointsToRW_to_raw_u64 {tags : TypeEnv} {m : Mem} {b o : Nat} {v : BitVec 64}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PointsToRW tags b o (.int .u64) (.int .u64 v) ∗ R) F) :
    PCMSt m (PointsToRaw b o Frac.full (Mem.encodeInt .u64 v) ∗ R) F := by
  unfold PointsToRW PointsTo at hs
  obtain ⟨bm, hs1⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨_, hs2⟩ := (hs1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs3 : PCMSt m ((pexists fun bm' => pexists fun bs =>
      ⌜encodeTyped? (.int .u64) (.int .u64 v) = some bs ∧
        (bm'.baseAddr.toNat + o) % alignofTy tags (.int .u64) = 0 ∧
        o + bs.length ≤ bm'.size⌝ ∗
      BlockInfo b bm' ∗ PointsToRaw b o Frac.full bs) ∗ (BlockInfo b bm ∗ R)) F :=
    hs2.conseq (by pcm_cancel)
  obtain ⟨bm', hs4⟩ := PCMSt.elim_exists_sep hs3
  obtain ⟨bs, hs5⟩ := PCMSt.elim_exists_sep hs4
  obtain ⟨⟨henc, _, _⟩, hs6⟩ := (hs5.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hbs : bs = Mem.encodeInt .u64 v := by
    unfold encodeTyped? at henc
    injection henc with henc'
    rw [← henc']; rfl
  subst hbs
  exact (hs6.conseq (by
    show (BlockInfo b bm' ∗ PointsToRaw b o Frac.full (Mem.encodeInt .u64 v)) ∗ (BlockInfo b bm ∗ R) ⊢
      (PointsToRaw b o Frac.full (Mem.encodeInt .u64 v) ∗ R) ∗ (BlockInfo b bm' ∗ BlockInfo b bm)
    pcm_cancel)).drop_right

private theorem pointsToRaw_split_prefix {b o : Nat} {q : Frac} (bs : List MemByte) (k : Nat) (hk : k ≤ bs.length) :
    PointsToRaw b o q bs ⊣⊢ PointsToRaw b o q (bs.take k) ∗ PointsToRaw b (o + k) q (bs.drop k) := by
  have h1 : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  conv => lhs; rw [h1]
  simpa [hlen] using PointsToRaw_append b o q (bs.take k) (bs.drop k)

private theorem readBytes_subslice {m : Mem} {b : BlockId} {o len : Nat} {bs : List MemByte}
    (hrd : m.readBytes b (Int64.ofInt (o : Int)) len = some bs)
    (hlim : o + len < ptrDiffLimit) {k n : Nat} (hkn : k + n ≤ len) :
    m.readBytes b (Int64.ofInt ((o + k : Nat) : Int)) n = some ((bs.drop k).take n) := by
  unfold Mem.readBytes at hrd ⊢
  cases hmb : m.blocks b with
  | none => rw [hmb] at hrd; cases hrd
  | some blk =>
    rw [hmb] at hrd
    by_cases hin : Mem.inBounds blk (Int64.ofInt (o : Int)) len = true
    · simp only [bind, Option.bind, hin, guard_true, pure, Pure.pure, Option.some.injEq] at hrd
      have hlo : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt (by omega)
      have hlo2 : (Int64.ofInt ((o + k : Nat) : Int)).toInt = ((o + k : Nat) : Int) := int64_ofNat_toInt (by omega)
      have hin1 := inBounds_iff.mp hin
      rw [hlo, Int.toNat_natCast] at hin1
      have hin2 : Mem.inBounds blk (Int64.ofInt ((o + k : Nat) : Int)) n = true := by
        rw [inBounds_iff, hlo2, Int.toNat_natCast]
        exact ⟨Int.natCast_nonneg _, by omega⟩
      simp only [bind, Option.bind, hin2, guard_true, pure, Pure.pure, Option.some.injEq]
      rw [hlo, Int.toNat_natCast] at hrd
      rw [hlo2, Int.toNat_natCast, ← hrd]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro i hi1 hi2
        simp [Nat.add_assoc]
    · simp only [bind, Option.bind, hin, guard, Bool.false_eq_true, ↓reduceIte] at hrd; cases hrd

private theorem int32_eq_of_toInt {v : BitVec 32} {k : Int} (hk : v.toInt = k)
    (hlo : -(2 ^ 31 : Int) ≤ k) (hhi : k < 2 ^ 31) :
    v = BitVec.ofInt 32 k := by
  apply BitVec.eq_of_toInt_eq
  rw [hk, BitVec.toInt_ofInt]
  exact (Int.bmod_eq_of_le_mul_two (by omega) (by omega)).symm

private theorem freeStack_one_dealloc {m : Mem} {b : BlockId} {sz : Nat} {bm : BlockMeta}
    {P : PProp} {F : Heaplet}
    (hs : PCMSt m (Dealloc b sz .stack ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full ((List.range sz).map fun _ => .undef) ∗ P) F) :
    PCMSt (m.freeStack [b]) P F := by
  have h1 : PCMSt m (Dealloc b sz .stack ∗ PointsToRaw b 0 Frac.full ((List.range sz).map fun _ => .undef) ∗ P) F :=
    (hs.conseq (by
      show Dealloc b sz .stack ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full ((List.range sz).map fun _ => .undef) ∗ P ⊢
        (Dealloc b sz .stack ∗ PointsToRaw b 0 Frac.full ((List.range sz).map fun _ => .undef) ∗ P) ∗ BlockInfo b bm
      pcm_cancel)).drop_right
  exact PCMSt.freeStack h1 (by simp)

private theorem pcmConseqRight {m : Mem} {A B C : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) (h : B ⊢ C) : PCMSt m (C ∗ A) F :=
  hs.conseq ((psep_comm A B).mp.trans (psep_mono_left h))

private theorem pcmConseqRightSplit {m : Mem} {A B C1 C2 : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) (h : B ⊢ C1 ∗ C2) : PCMSt m (C1 ∗ C2 ∗ A) F :=
  hs.conseq ((psep_comm A B).mp.trans ((psep_mono_left h).trans (psep_assoc _ _ _).mp))

private theorem pcmConseqRight2Split {m : Mem} {S1 S2 B C1 C2 : PProp} {F : Heaplet}
    (hs : PCMSt m (S1 ∗ S2 ∗ B) F) (h : B ⊢ C1 ∗ C2) : PCMSt m (C1 ∗ C2 ∗ S1 ∗ S2) F :=
  hs.conseq ((by pcm_cancel : S1 ∗ S2 ∗ B ⊢ B ∗ S1 ∗ S2).trans ((psep_mono_left h).trans (psep_assoc _ _ _).mp))

private theorem pcmDropLeft {m : Mem} {A B : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) : PCMSt m B F :=
  (hs.conseq (psep_comm A B).mp).drop_right

/-! ## 2. `nghttp3_settingslen_version` (V1..V4) -/

def settingslenVersionSpec : PCMFnSpec where
  paramTys := [.int .i32]
  retTy := sizeTy
  ghost := BitVec 32
  pre := fun ver args =>
    ⌜args = [.int .i32 ver] ∧ ver.toInt ∈ ([1, 2, 3, 4] : List Int)⌝
  post := fun ver _ rv =>
    ⌜rv = .int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))⌝

theorem settingslen_version_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hszS : sizeofTy prog.tags (.structTy "nghttp3_settings") = 72)
    (halS : alignofTy prog.tags (.structTy "nghttp3_settings") = 8)
    (hflH3 : fieldLayout? prog.tags (.structTy "nghttp3_settings") "h3_datagram" = some (33, u8sTy))
    (hflOrig : fieldLayout? prog.tags (.structTy "nghttp3_settings") "origin_list" =
      some (40, .ptr (.const_ (.typedef "nghttp3_vec" (.structTy "nghttp3_vec")))))
    (hflRate : fieldLayout? prog.tags (.structTy "nghttp3_settings") "glitch_ratelim_rate" = some (56, u64sTy)) :
    PCMBodyValid prog cfg ext n "nghttp3_settingslen_version"
      settingsTU_fn_nghttp3_settingslen_version settingslenVersionSpec := by
  pcm_enter
  have ⟨⟨hargs, hver⟩, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1; injection ha1 with _ ha1'
  rw [ha1'] at _hSt
  have hszT : sizeofTy prog.tags settingsTy = 72 := by simpa [sizeofTy, sizeofAux, settingsTy] using hszS
  have halT : alignofTy prog.tags settingsTy = 8 := by simpa [alignofTy, alignofAux, settingsTy] using halS
  have objectTy : ((bindingFn? prog.fnProtos settingsTy).map Prod.snd).getD settingsTy = settingsTy := rfl
  have hflH3T : fieldLayout? prog.tags settingsTy "h3_datagram" = some (33, u8sTy) := by
    simpa [fieldLayout?, CTy.unqual, settingsTy] using hflH3
  have hflOrigT : fieldLayout? prog.tags settingsTy "origin_list" =
      some (40, .ptr (.const_ (.typedef "nghttp3_vec" (.structTy "nghttp3_vec")))) := by
    simpa [fieldLayout?, CTy.unqual, settingsTy] using hflOrig
  have hflRateT : fieldLayout? prog.tags settingsTy "glitch_ratelim_rate" = some (56, u64sTy) := by
    simpa [fieldLayout?, CTy.unqual, settingsTy] using hflRate
  -- Step `.block`, `.decl settings`, then allocate local struct `settings` (72 bytes, align 8)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hszLt : max 1 (sizeofTy prog.tags settingsTy) < ptrDiffLimit := by
    rw [hszT, ptrDiffLimit_val]; decide
  have halPos : 0 < max 1 (alignofTy prog.tags settingsTy) := by rw [halT]; decide
  refine WP.of_localDecl_none rfl hszLt halPos ?_
  intro base bid m1 hba halloc
  have hSt1 := PCMSt.alloc _hSt (max 1 (sizeofTy prog.tags settingsTy))
    (max 1 (alignofTy prog.tags settingsTy)) .rw .stack base (fun _ => .undef) hszLt halPos hba
  rw [halloc] at hSt1
  dsimp only at hSt1
  -- Step past empty decls, `.nop`, `.switchStmt`, read `settings_version`
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  pcm_step
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
  rcases hver with hv1 | hv2 | hv3 | hv4
  · -- ver = 1 → 34 (case 1 at index 6 → drop 7)
    have hveq : _g = BitVec.ofInt 32 1 := int32_eq_of_toInt hv1 (by omega) (by omega)
    subst hveq
    refine wp_switch_drop 7 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; unfold memberPath?; rw [hflH3T]; rfl) ?_
    refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
    have htyH3 : exprType? prog.tags
        ((({ name := "settings", ty := settingsTy } : VarDecl).name, bid, settingsTy) ::
         ("settings_version", _b, .int .i32) :: (prog.fnStatics "nghttp3_settingslen_version" ++ prog.globalEnv))
        prog.fnProtos ((CExpr.var "settings").member "h3_datagram").paren.paren = some u8sTy := by
      simp only [exprType?, List.lookup, beq_self_eq_true, objectTy, Option.bind_some, hflH3T]; rfl
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; rw [htyH3]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary evalIntBinary valAsInt?
      simp [CTy.isPtr, CTy.unqual, IntKind.promote, IntKind.rank, IntKind.usualArith, ofIntExact,
        IntKind.signed, IntKind.bits, sizeofTy, u8sTy]
      exact ⟨rfl, rfl, rfl⟩) ?_
    have hStFree := freeStack_one_dealloc hSt1
    have hStParam := PCMSt.free_stackSlot hStFree
    refine WP.of_det (by
      unfold stepDet
      simp [unwindReturn, Cont.topRetTy, CTy.isVoid, CTy.unqual, castVal_u64_id _ sizeTy rfl]; rfl) ?_
    exact hk (.int .u64 34#64) _ _ (hStParam.intro_pure_only rfl) trivial
  · -- ver = 2 → 48 (case 2 at index 4 → drop 5)
    have hveq : _g = BitVec.ofInt 32 2 := int32_eq_of_toInt hv2 (by omega) (by omega)
    subst hveq
    refine wp_switch_drop 5 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; unfold memberPath?; rw [hflOrigT]; rfl) ?_
    refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
    have htyOrig : exprType? prog.tags
        ((({ name := "settings", ty := settingsTy } : VarDecl).name, bid, settingsTy) ::
         ("settings_version", _b, .int .i32) :: (prog.fnStatics "nghttp3_settingslen_version" ++ prog.globalEnv))
        prog.fnProtos ((CExpr.var "settings").member "origin_list").paren.paren =
        some (.ptr (.const_ (.typedef "nghttp3_vec" (.structTy "nghttp3_vec")))) := by
      simp only [exprType?, List.lookup, beq_self_eq_true, objectTy, Option.bind_some, hflOrigT]; rfl
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; rw [htyOrig]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary evalIntBinary valAsInt?
      simp [CTy.isPtr, CTy.unqual, IntKind.promote, IntKind.rank, IntKind.usualArith, ofIntExact,
        IntKind.signed, IntKind.bits, sizeofTy]
      exact ⟨rfl, rfl, rfl⟩) ?_
    have hStFree := freeStack_one_dealloc hSt1
    have hStParam := PCMSt.free_stackSlot hStFree
    refine WP.of_det (by
      unfold stepDet
      simp [unwindReturn, Cont.topRetTy, CTy.isVoid, CTy.unqual, castVal_u64_id _ sizeTy rfl]; rfl) ?_
    exact hk (.int .u64 48#64) _ _ (hStParam.intro_pure_only rfl) trivial
  · -- ver = 3 → 64 (case 3 at index 2 → drop 3)
    have hveq : _g = BitVec.ofInt 32 3 := int32_eq_of_toInt hv3 (by omega) (by omega)
    subst hveq
    refine wp_switch_drop 3 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; unfold memberPath?; rw [hflRateT]; rfl) ?_
    refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
    have htyRate : exprType? prog.tags
        ((({ name := "settings", ty := settingsTy } : VarDecl).name, bid, settingsTy) ::
         ("settings_version", _b, .int .i32) :: (prog.fnStatics "nghttp3_settingslen_version" ++ prog.globalEnv))
        prog.fnProtos ((CExpr.var "settings").member "glitch_ratelim_rate").paren.paren = some u64sTy := by
      simp only [exprType?, List.lookup, beq_self_eq_true, objectTy, Option.bind_some, hflRateT]; rfl
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; rw [htyRate]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary evalIntBinary valAsInt?
      simp [CTy.isPtr, CTy.unqual, IntKind.promote, IntKind.rank, IntKind.usualArith, ofIntExact,
        IntKind.signed, IntKind.bits, sizeofTy, u64sTy]
      exact ⟨rfl, rfl, rfl⟩) ?_
    have hStFree := freeStack_one_dealloc hSt1
    have hStParam := PCMSt.free_stackSlot hStFree
    refine WP.of_det (by
      unfold stepDet
      simp [unwindReturn, Cont.topRetTy, CTy.isVoid, CTy.unqual, castVal_u64_id _ sizeTy rfl]; rfl) ?_
    exact hk (.int .u64 64#64) _ _ (hStParam.intro_pure_only rfl) trivial
  · -- ver = 4 → 72 (case 4 at index 0 → drop 1)
    have hveq : _g = BitVec.ofInt 32 4 := int32_eq_of_toInt hv4 (by omega) (by omega)
    subst hveq
    refine wp_switch_drop 1 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    have htyS : exprType? prog.tags
        ((({ name := "settings", ty := settingsTy } : VarDecl).name, bid, settingsTy) ::
         ("settings_version", _b, .int .i32) :: (prog.fnStatics "nghttp3_settingslen_version" ++ prog.globalEnv))
        prog.fnProtos (CExpr.var "settings").paren.paren = some settingsTy := by
      simp only [exprType?, List.lookup, beq_self_eq_true, objectTy]
    refine WP.of_exprPure (by unfold stepExprPure; dsimp only; rw [htyS]; rfl) ?_
    rw [hszT]
    have hStFree := freeStack_one_dealloc hSt1
    have hStParam := PCMSt.free_stackSlot hStFree
    refine WP.of_det (by
      unfold stepDet
      simp [unwindReturn, Cont.topRetTy, CTy.isVoid, CTy.unqual, castVal_u64_id _ sizeTy rfl]; rfl) ?_
    exact hk (.int .u64 72#64) _ _ (hStParam.intro_pure_only rfl) trivial

/-! ## 3. `nghttp3_settings_default_versioned` (Public API, V1..V4) -/

def settingsDefaultVersionedSpec : PCMFnSpec where
  paramTys := [.int .i32, .ptr settingsTy]
  retTy := .void
  ghost := BitVec 32 × BlockId × Nat × BlockMeta
  pre := fun g args =>
    let (ver, b, o, bm) := g
    ⌜args = [.int .i32 ver, .ptr b (Int64.ofInt (o : Int))] ∧
      ver.toInt ∈ ([1, 2, 3, 4] : List Int) ∧
      bm.perm = .rw ∧ (bm.baseAddr.toNat + o) % 8 = 0 ∧
      o + settingsLen ver.toInt ≤ bm.size ∧ o + settingsLen ver.toInt < ptrDiffLimit⌝ ∗
    BlockInfo b bm ∗ Uninit b o (settingsLen ver.toInt)
  post := fun g _ rv =>
    let (ver, b, o, bm) := g
    ⌜rv = .void⌝ ∗ BlockInfo b bm ∗ PointsToRaw b o Frac.full (settingsDefaultBytes ver.toInt)

/-- Step a single `settings->field = rhs;` write of a 64-bit integer field at offset `o + foff`. -/
private theorem wp_write_settings_u64 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b bS : BlockId} {o foff : Nat} {bm : BlockMeta} {oldBs : List MemByte}
    {fld : String} {fty : CTy} {v : BitVec 64} {rhs : CExpr}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags settingsTy fld = some (foff, fty))
    (hu : fty.unqual = .int .u64)
    (hnc : fty.isConst = false)
    (hsk : scalarKind? fty = some (.int .u64))
    (hfoff8 : foff % 8 = 0)
    (hlook : env.lookup "settings" = some (bS, .ptr settingsTy))
    (hrw : bm.perm = .rw) (hal : (bm.baseAddr.toNat + o) % 8 = 0)
    (hsz : o + foff + 8 ≤ bm.size) (hlim : o + foff < ptrDiffLimit)
    (hlen : oldBs.length = 8)
    (hs : PCMSt m (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        BlockInfo b bm ∗ PointsToRaw b (o + foff) Frac.full oldBs ∗ R) F)
    (hrhs : ∀ {fs ctx mods},
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u64 v) (.int .u64)) fs) ctx mods) env blks m os k) Φ →
      WP prog cfg ext n
        (.running (.expr (.eval .rval rhs fs) ctx mods) env blks m os k) Φ)
    (hk : ∀ m',
      PCMSt m' (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        BlockInfo b bm ∗ PointsToRaw b (o + foff) Frac.full (Mem.encodeInt .u64 v) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.expr (.assign .eq (.arrow (.var "settings") fld) rhs))) env blks m os k) Φ := by
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have hreadS := PCMSt.read_stackSlot rfl hs
  refine WP.of_exprPure (by
    unfold stepExprPure; dsimp only
    rw [hlook]
    simp only [readPlace, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
      bind, Option.bind, hreadS, Option.map]; rfl) ?_
  have hoff_add : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (foff : Int)) =
      Int64.ofInt ((o + foff : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  refine WP.of_exprPure (by
    unfold stepExprPure; dsimp only
    simp only [CTy.decay, CTy.unqual, hfl, bind, Option.bind, pure, Pure.pure, readPlace, hoff_add]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine hrhs ?_
  have hsAny : PCMSt m (PointsToAny prog.tags b (o + foff) (.int .u64) ∗
      (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ BlockInfo b bm ∗ R)) F :=
    hs.conseq (by
      have hconv := pointsToRaw_to_pointsToAny_u64 (tags := prog.tags) (b := b) (o := o + foff)
        hrw (by omega) hsz hlen
      calc StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
            BlockInfo b bm ∗ PointsToRaw b (o + foff) Frac.full oldBs ∗ R
          ⊢ (BlockInfo b bm ∗ PointsToRaw b (o + foff) Frac.full oldBs) ∗
            (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ R) := by pcm_cancel
        _ ⊢ (BlockInfo b bm ∗ PointsToAny prog.tags b (o + foff) (.int .u64)) ∗
            (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ R) := psep_mono_left hconv
        _ ⊢ PointsToAny prog.tags b (o + foff) (.int .u64) ∗
            (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ BlockInfo b bm ∗ R) := by pcm_cancel)
  refine WP.assign_pointsToAny (ty := .int .u64) hu hnc hsk rfl (castVal_u64_id m fty hu v) hsAny ?_
  intro m' hsW
  have hsRaw := PCMSt.pointsToRW_to_raw_u64 hsW
  refine WP.of_det rfl ?_
  exact hk m' (hsRaw.conseq (by pcm_cancel))

private theorem eval_1ull_shl62_sub1 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {s1 s2 s3 : LitSuffix} {r1 r2 r3 : LitRadix} {y1 y2 y3 : Option String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 ((1#64 <<< 62) - 1#64)) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u64 s1 r1 y1) (.lit 62 .i32 s2 r2 y2))) (.lit 1 .i32 s3 r3 y3))) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure applyBinary evalIntBinary valAsInt? ofIntCast
    simp [CTy.isPtr, CTy.unqual, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits]
    exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure applyBinary evalIntBinary valAsInt? ofIntCast
    simp [CTy.isPtr, CTy.unqual, IntKind.signed, IntKind.bits]
    rfl) ?_
  exact hk

/-- Step a single `settings->field = <int literal>;` write of a 64-bit integer field. -/
private theorem wp_write_settings_u64_lit {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b bS : BlockId} {o foff kNat : Nat} {bm : BlockMeta} {oldBs : List MemByte}
    {fld : String} {fty : CTy} {sLit : LitSuffix} {rLit : LitRadix} {yLit : Option String}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags settingsTy fld = some (foff, fty))
    (hu : fty.unqual = .int .u64)
    (hnc : fty.isConst = false)
    (hsk : scalarKind? fty = some (.int .u64))
    (hfoff8 : foff % 8 = 0)
    (hkLt : kNat < 2 ^ 31)
    (hlook : env.lookup "settings" = some (bS, .ptr settingsTy))
    (hrw : bm.perm = .rw) (hal : (bm.baseAddr.toNat + o) % 8 = 0)
    (hsz : o + foff + 8 ≤ bm.size) (hlim : o + foff < ptrDiffLimit)
    (hlen : oldBs.length = 8)
    (hs : PCMSt m (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        BlockInfo b bm ∗ PointsToRaw b (o + foff) Frac.full oldBs ∗ R) F)
    (hk : ∀ m',
      PCMSt m' (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        BlockInfo b bm ∗ PointsToRaw b (o + foff) Frac.full (Mem.encodeInt .u64 (BitVec.ofNat 64 kNat)) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.expr (.assign .eq (.arrow (.var "settings") fld) (.lit (kNat : Int) .i32 sLit rLit yLit)))) env blks m os k) Φ := by
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have hreadS := PCMSt.read_stackSlot rfl hs
  refine WP.of_exprPure (by
    unfold stepExprPure; dsimp only
    rw [hlook]
    simp only [readPlace, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
      bind, Option.bind, hreadS, Option.map]; rfl) ?_
  have hoff_add : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (foff : Int)) =
      Int64.ofInt ((o + foff : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  refine WP.of_exprPure (by
    unfold stepExprPure; dsimp only
    simp only [CTy.decay, CTy.unqual, hfl, bind, Option.bind, pure, Pure.pure, readPlace, hoff_add]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have hsAny : PCMSt m (PointsToAny prog.tags b (o + foff) (.int .u64) ∗
      (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ BlockInfo b bm ∗ R)) F :=
    hs.conseq (by
      have hconv := pointsToRaw_to_pointsToAny_u64 (tags := prog.tags) (b := b) (o := o + foff)
        hrw (by omega) hsz hlen
      calc StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
            BlockInfo b bm ∗ PointsToRaw b (o + foff) Frac.full oldBs ∗ R
          ⊢ (BlockInfo b bm ∗ PointsToRaw b (o + foff) Frac.full oldBs) ∗
            (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ R) := by pcm_cancel
        _ ⊢ (BlockInfo b bm ∗ PointsToAny prog.tags b (o + foff) (.int .u64)) ∗
            (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ R) := psep_mono_left hconv
        _ ⊢ PointsToAny prog.tags b (o + foff) (.int .u64) ∗
            (StackSlot prog.tags bS (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ BlockInfo b bm ∗ R) := by pcm_cancel)
  refine WP.assign_pointsToAny (ty := .int .u64) hu hnc hsk rfl (castVal_i32_to_u64 m fty hu kNat hkLt) hsAny ?_
  intro m' hsW
  have hsRaw := PCMSt.pointsToRW_to_raw_u64 hsW
  refine WP.of_det rfl ?_
  exact hk m' (hsRaw.conseq (by pcm_cancel))

theorem settings_default_versioned_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hSLValid : PCMFnValid prog cfg ext n "nghttp3_settingslen_version" settingslenVersionSpec)
    (hprotoSL : prog.fnProtos "nghttp3_settingslen_version" = some (sizeTy, [.int .i32], false))
    (hfnMemset : prog.fns "memset" = none)
    (hprotoMemset : prog.fnProtos "memset" = some (.ptr .void, [.ptr .void, .int .i32, sizeTy], false))
    (hlookSL : (prog.fnStatics "nghttp3_settings_default_versioned" ++ prog.globalEnv).lookup "nghttp3_settingslen_version" = none)
    (hlookMemset : (prog.fnStatics "nghttp3_settings_default_versioned" ++ prog.globalEnv).lookup "memset" = none)
    (henumSL : enumConst? prog.tags "nghttp3_settingslen_version" = none)
    (henumMemset : enumConst? prog.tags "memset" = none)
    (hextMemset : ∀ args m os out, ext "memset" args m os out ↔ Libc.ExtStep "memset" args m os out)
    (hflMax : fieldLayout? prog.tags (.structTy "nghttp3_settings") "max_field_section_size" = some (0, u64sTy))
    (hflDt : fieldLayout? prog.tags (.structTy "nghttp3_settings") "qpack_encoder_max_dtable_capacity" = some (16, sizeTy))
    (hflBurst : fieldLayout? prog.tags (.structTy "nghttp3_settings") "glitch_ratelim_burst" = some (48, u64sTy))
    (hflRate : fieldLayout? prog.tags (.structTy "nghttp3_settings") "glitch_ratelim_rate" = some (56, u64sTy)) :
    PCMBodyValid prog cfg ext n "nghttp3_settings_default_versioned"
      settingsTU_fn_nghttp3_settings_default_versioned settingsDefaultVersionedSpec := by
  pcm_enter
  rcases _g with ⟨ver, b, o, bm⟩
  have ⟨⟨hargs, hver, hrw, hal, hsz, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha1 with _ ha1'; injection ha23 with ha2
  rw [ha1'] at _hSt; subst ha2
  have hflMaxT : fieldLayout? prog.tags settingsTy "max_field_section_size" = some (0, u64sTy) := by
    simpa [fieldLayout?, CTy.unqual, settingsTy] using hflMax
  have hflDtT : fieldLayout? prog.tags settingsTy "qpack_encoder_max_dtable_capacity" = some (16, sizeTy) := by
    simpa [fieldLayout?, CTy.unqual, settingsTy] using hflDt
  have hflBurstT : fieldLayout? prog.tags settingsTy "glitch_ratelim_burst" = some (48, u64sTy) := by
    simpa [fieldLayout?, CTy.unqual, settingsTy] using hflBurst
  have hflRateT : fieldLayout? prog.tags settingsTy "glitch_ratelim_rate" = some (56, u64sTy) := by
    simpa [fieldLayout?, CTy.unqual, settingsTy] using hflRate
  -- 1. Step `.block`, `.decl len = nghttp3_settingslen_version(settings_version)`
  pcm_steps
  have hcoSL : coerceCallArgs _m settingslenVersionSpec.paramTys settingslenVersionSpec.variadic
      [(.int .i32 ver, (CTy.int .i32).decay)] = some [.int .i32 ver] := by
    simp [settingslenVersionSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
      IntKind.signed, ofIntCast]
    congr 1; exact BitVec.ofInt_toInt
  refine WP.call_args_pcm (S := settingslenVersionSpec) ver hSLValid rfl hcoSL
    (_hSt.conseq (by
      show _ ⊢ ⌜([Val.int .i32 ver] : List Val) = [Val.int .i32 ver] ∧ ver.toInt ∈ ([1, 2, 3, 4] : List Int)⌝ ∗ _
      exact psep_pure_intro_left ⟨rfl, hver⟩ (Entails.refl _)))
    trivial ?_
  intro rvSL m1 os1 hStSLRaw _
  dsimp only [settingslenVersionSpec] at hStSLRaw
  obtain ⟨hrvSL, _hSt⟩ := hStSLRaw.elim_pure_left
  clear hStSLRaw; subst hrvSL
  -- 2. Initialize local `size_t len` and call `memset(settings, 0, len)`
  pcm_steps
  have hposLen : 0 < settingsLen ver.toInt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
    rcases hver with h | h | h | h <;> rw [h] <;> decide
  have hlen_lt : settingsLen ver.toInt < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hcoMS : coerceCallArgs _mLocal (ngMemsetSpec sizeTy).paramTys (ngMemsetSpec sizeTy).variadic
      (([] ++ [(.ptr b (Int64.ofInt (o : Int)), (CTy.ptr settingsTy).decay)] ++
        [(.int .i32 (BitVec.ofInt 32 0), (CTy.int .i32).decay)]) ++
        [(.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt)), sizeTy.decay)]) =
      some [.ptr b (Int64.ofInt (o : Int)), .int .i32 (BitVec.ofInt 32 0),
            .int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))] := by
    simp [ngMemsetSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
      IntKind.signed, ofIntCast]
    refine ⟨rfl, ?_⟩
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hlen_lt]
  have hStPreMS := pcmConseqRight2Split _hSt
    (B := BlockInfo b bm ∗ Uninit b o (settingsLen ver.toInt))
    (C1 := (ngMemsetSpec sizeTy).pre (b, o, BitVec.ofInt 32 0, settingsLen ver.toInt)
      [.ptr b (Int64.ofInt (o : Int)), .int .i32 (BitVec.ofInt 32 0),
       .int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))]) (C2 := BlockInfo b bm) (by
    dsimp only [ngMemsetSpec]
    have hdup : BlockInfo b bm ⊢ BlockInfo b bm ∗ BlockInfo b bm := duplicable_dup (BlockInfo b bm)
    have hB : BlockInfo b bm ⊢ pexists fun bm' => ⌜bm'.perm = .rw ∧ o + settingsLen ver.toInt ≤ bm'.size⌝ ∗ BlockInfo b bm' :=
      pexists_intro bm (psep_pure_intro_left ⟨hrw, hsz⟩ (Entails.refl _))
    have hp : ([Val.ptr b (Int64.ofInt (o : Int)), Val.int .i32 (BitVec.ofInt 32 0),
        Val.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))] : List Val) =
        [.ptr b (Int64.ofInt (o : Int)), .int .i32 (BitVec.ofInt 32 0),
         .int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))] ∧
        0 < settingsLen ver.toInt ∧ o + settingsLen ver.toInt < ptrDiffLimit := ⟨rfl, hposLen, hlim⟩
    calc BlockInfo b bm ∗ Uninit b o (settingsLen ver.toInt)
        ⊢ (BlockInfo b bm ∗ BlockInfo b bm) ∗ Uninit b o (settingsLen ver.toInt) := psep_mono_left hdup
      _ ⊢ (BlockInfo b bm ∗ Uninit b o (settingsLen ver.toInt)) ∗ BlockInfo b bm := by pcm_cancel
      _ ⊢ (⌜_⌝ ∗ (pexists fun bm' => ⌜bm'.perm = .rw ∧ o + settingsLen ver.toInt ≤ bm'.size⌝ ∗ BlockInfo b bm') ∗
           Uninit b o (settingsLen ver.toInt)) ∗ BlockInfo b bm :=
          psep_mono_left (psep_pure_intro_left hp (psep_mono_left hB)))
  refine WP.call_args_pcm (S := ngMemsetSpec sizeTy) (b, o, BitVec.ofInt 32 0, settingsLen ver.toInt)
    (ngMemset_valid hfnMemset hextMemset n) rfl hcoMS hStPreMS trivial ?_
  intro rvMS m2 os2 hSt2Raw _
  dsimp only [ngMemsetSpec] at hSt2Raw
  obtain ⟨hrvMS, hSt2a⟩ := (hSt2Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hSt2Raw; subst hrvMS
  obtain ⟨bm', hSt2b⟩ := PCMSt.elim_exists_sep (hSt2a.conseq (psep_assoc _ _ _).mp)
  obtain ⟨_, hSt2c⟩ := (hSt2b.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hSt2d := pcmDropLeft hSt2c
  have hzb : List.replicate (settingsLen ver.toInt) (MemByte.byte (UInt8.ofNat ((BitVec.ofInt 32 0).toNat % 256))) =
      zeroBytes (settingsLen ver.toInt) := rfl
  rw [hzb] at hSt2d
  -- Discard `memset` result, step into `switch (settings_version)`, read `settings_version`
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have _hSt := hSt2d
  pcm_step
  -- Helper: execute `max_field_section_size = (1ULL << 62) - 1; qpack_encoder_max_dtable_capacity = 4096; break;`
  -- on `[0..24)` zeroed bytes + arbitrary tail `tailBs` at `o + 24`, then return `.void`!
  have htail_finish : ∀ {bLen bVer bSet : BlockId} {envSw envBody envParams : Env}
      (hlookSet : envSw.lookup "settings" = some (bSet, .ptr settingsTy))
      (mCur : Mem) (tailBs : List MemByte)
      (hTailEq : maxFieldBytes ++ zeroBytes 8 ++ dtableBytes ++ tailBs = settingsDefaultBytes ver.toInt)
      (hStCur : PCMSt mCur (PointsToRaw b o Frac.full (zeroBytes 24) ∗
          PointsToRaw b (o + 24) Frac.full tailBs ∗
          BlockInfo b bm ∗
          StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
          StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗
          StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp) _F),
      WP prog cfg ext n
        (.running (.stmt (.expr (.assign .eq (.arrow (.var "settings") "max_field_section_size")
            (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u64 .ULL) (.lit 62 .i32))) (.lit 1 .i32))))))
          envSw [] mCur os2
          (.stmts
            [.expr (.assign .eq (.arrow (.var "settings") "qpack_encoder_max_dtable_capacity") (.lit 4096 .i32)),
             .breakStmt]
            (.blockEnd envBody [bLen]
              (.switchCont (.stmts [] (.blockEnd envParams [bSet, bVer]
                (.callFrame _env _blks .void settingsTU_fn_nghttp3_settings_default_versioned.body _fs _ctx _k))))))) _Φ := by
    intro bLen bVer bSet envSw envBody envParams hlookSet mCur tailBs hTailEq hStCur
    have hsz24 : o + 24 ≤ bm.size := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
      rcases hver with h | h | h | h <;> rw [h] at hsz <;>
        first | (change o + 34 ≤ bm.size at hsz; omega)
              | (change o + 48 ≤ bm.size at hsz; omega)
              | (change o + 64 ≤ bm.size at hsz; omega)
              | (change o + 72 ≤ bm.size at hsz; omega)
    have hlim24 : o + 24 < ptrDiffLimit := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
      rcases hver with h | h | h | h <;> rw [h] at hlim <;>
        first | (change o + 34 < ptrDiffLimit at hlim; omega)
              | (change o + 48 < ptrDiffLimit at hlim; omega)
              | (change o + 64 < ptrDiffLimit at hlim; omega)
              | (change o + 72 < ptrDiffLimit at hlim; omega)
    -- Split `zeroBytes 24` into `[0..8)`, `[8..16)`, `[16..24)`
    have hz24 : zeroBytes 24 = zeroBytes 8 ++ zeroBytes 8 ++ zeroBytes 8 := by decide
    have hsplit24 : PointsToRaw b o Frac.full (zeroBytes 24) ⊢
        PointsToRaw b (o + 0) Frac.full (zeroBytes 8) ∗
        PointsToRaw b (o + 8) Frac.full (zeroBytes 8) ∗
        PointsToRaw b (o + 16) Frac.full (zeroBytes 8) := by
      rw [hz24]
      refine (PointsToRaw_append b o Frac.full (zeroBytes 8 ++ zeroBytes 8) (zeroBytes 8)).mp.trans ?_
      refine (psep_mono_left (PointsToRaw_append b o Frac.full (zeroBytes 8) (zeroBytes 8)).mp).trans ?_
      simp only [zeroBytes, List.length_append, List.length_replicate, Nat.add_zero]
      exact (psep_assoc _ _ _).mp
    have hStA : PCMSt mCur (StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        BlockInfo b bm ∗ PointsToRaw b (o + 0) Frac.full (zeroBytes 8) ∗
        (PointsToRaw b (o + 8) Frac.full (zeroBytes 8) ∗
         PointsToRaw b (o + 16) Frac.full (zeroBytes 8) ∗
         PointsToRaw b (o + 24) Frac.full tailBs ∗
         StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
         StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗ pemp)) _F :=
      hStCur.conseq ((psep_mono_left hsplit24).trans (by pcm_cancel))
    -- Write `settings->max_field_section_size = ((1ULL << 62) - 1)`
    refine wp_write_settings_u64 (foff := 0) (v := (1#64 <<< 62) - 1#64)
      hflMaxT rfl rfl rfl (by decide) hlookSet hrw hal (by omega) (by omega) (by decide) hStA
      (fun hk1 => eval_1ull_shl62_sub1 hk1) ?_
    intro m3 hSt3
    refine WP.of_det rfl ?_
    -- Write `settings->qpack_encoder_max_dtable_capacity = 4096`
    have hStB : PCMSt m3 (StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        BlockInfo b bm ∗ PointsToRaw b (o + 16) Frac.full (zeroBytes 8) ∗
        (PointsToRaw b (o + 0) Frac.full maxFieldBytes ∗
         PointsToRaw b (o + 8) Frac.full (zeroBytes 8) ∗
         PointsToRaw b (o + 24) Frac.full tailBs ∗
         StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
         StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗ pemp)) _F :=
      hSt3.conseq (by pcm_cancel)
    refine wp_write_settings_u64_lit (foff := 16) (kNat := 4096)
      hflDtT rfl rfl rfl (by decide) (by decide) hlookSet hrw hal (by omega) (by omega) (by decide) hStB ?_
    intro m4 hSt4
    -- Step `.nop`, `.breakStmt`, unwind switch, `.stmts []`, exit block, free `len` + params, return `.void`!
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    -- Now at `m4.freeStack [bLen]`, then `.callFrame` frees `[bSet, bVer]`
    have hMerge : PointsToRaw b (o + 0) Frac.full maxFieldBytes ∗
        PointsToRaw b (o + 8) Frac.full (zeroBytes 8) ∗
        PointsToRaw b (o + 16) Frac.full dtableBytes ∗
        PointsToRaw b (o + 24) Frac.full tailBs ⊢
        PointsToRaw b o Frac.full (settingsDefaultBytes ver.toInt) := by
      rw [← hTailEq]
      have h1 : PointsToRaw b (o + 0) Frac.full maxFieldBytes ∗ PointsToRaw b (o + 8) Frac.full (zeroBytes 8) ⊢
          PointsToRaw b o Frac.full (maxFieldBytes ++ zeroBytes 8) := by
        have hl8 : maxFieldBytes.length = 8 := by decide
        have h := (PointsToRaw_append b o Frac.full maxFieldBytes (zeroBytes 8)).mpr
        rw [Nat.add_zero]; rwa [hl8] at h
      have h2 : PointsToRaw b o Frac.full (maxFieldBytes ++ zeroBytes 8) ∗ PointsToRaw b (o + 16) Frac.full dtableBytes ⊢
          PointsToRaw b o Frac.full (maxFieldBytes ++ zeroBytes 8 ++ dtableBytes) := by
        have hlen16 : (maxFieldBytes ++ zeroBytes 8).length = 16 := by decide
        have h := (PointsToRaw_append b o Frac.full (maxFieldBytes ++ zeroBytes 8) dtableBytes).mpr
        rwa [hlen16] at h
      have h3 : PointsToRaw b o Frac.full (maxFieldBytes ++ zeroBytes 8 ++ dtableBytes) ∗ PointsToRaw b (o + 24) Frac.full tailBs ⊢
          PointsToRaw b o Frac.full (maxFieldBytes ++ zeroBytes 8 ++ dtableBytes ++ tailBs) := by
        have hlen24 : (maxFieldBytes ++ zeroBytes 8 ++ dtableBytes).length = 24 := by decide
        have h := (PointsToRaw_append b o Frac.full (maxFieldBytes ++ zeroBytes 8 ++ dtableBytes) tailBs).mpr
        rwa [hlen24] at h
      calc _ ⊢ ((PointsToRaw b (o + 0) Frac.full maxFieldBytes ∗ PointsToRaw b (o + 8) Frac.full (zeroBytes 8)) ∗
              PointsToRaw b (o + 16) Frac.full dtableBytes) ∗ PointsToRaw b (o + 24) Frac.full tailBs := by pcm_cancel
        _ ⊢ (PointsToRaw b o Frac.full (maxFieldBytes ++ zeroBytes 8) ∗ PointsToRaw b (o + 16) Frac.full dtableBytes) ∗
              PointsToRaw b (o + 24) Frac.full tailBs := psep_mono_left (psep_mono_left h1)
        _ ⊢ PointsToRaw b o Frac.full (maxFieldBytes ++ zeroBytes 8 ++ dtableBytes) ∗
              PointsToRaw b (o + 24) Frac.full tailBs := psep_mono_left h2
        _ ⊢ _ := h3
    have hSt4' : PCMSt m4 (StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
        StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗
        BlockInfo b bm ∗ PointsToRaw b o Frac.full (settingsDefaultBytes ver.toInt)) _F :=
      hSt4.conseq ((by pcm_cancel : _ ⊢ StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
        StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗
        BlockInfo b bm ∗ (PointsToRaw b (o + 0) Frac.full maxFieldBytes ∗
          PointsToRaw b (o + 8) Frac.full (zeroBytes 8) ∗
          PointsToRaw b (o + 16) Frac.full dtableBytes ∗
          PointsToRaw b (o + 24) Frac.full tailBs)).trans
        (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right hMerge)))))
    have hStFreeLen := PCMSt.free_stackSlot hSt4'
    have hStFreeParams : PCMSt ((m4.freeStack [bLen]).freeStack [bSet, bVer])
        (BlockInfo b bm ∗ PointsToRaw b o Frac.full (settingsDefaultBytes ver.toInt)) _F := by
      rw [SepLogic.PCM.freeStack_cons]
      exact PCMSt.free_stackSlot (PCMSt.free_stackSlot hStFreeLen)
    refine WP.of_det (by unfold stepDet; simp [CTy.isVoid, CTy.unqual]; rfl) ?_
    exact hk .void _ _ (hStFreeParams.intro_pure_left rfl) trivial
  -- Helper: execute V3/V4 prefix `glitch_ratelim_burst = 1000; glitch_ratelim_rate = 33;` then fall through to `htail_finish`
  have hv34_body : ∀ {bLen bVer bSet : BlockId} {envSw envBody envParams : Env}
      (hlookSet : envSw.lookup "settings" = some (bSet, .ptr settingsTy))
      (suffixBs : List MemByte)
      (hSufEq : maxFieldBytes ++ zeroBytes 8 ++ dtableBytes ++ (zeroBytes 24 ++ burstBytes ++ rateBytes ++ suffixBs) =
        settingsDefaultBytes ver.toInt)
      (hsz64 : o + 64 ≤ bm.size) (hlim64 : o + 64 < ptrDiffLimit)
      (hStIn : PCMSt m2 (PointsToRaw b o Frac.full (zeroBytes 48) ∗
          PointsToRaw b (o + 48) Frac.full (zeroBytes 16) ∗
          PointsToRaw b (o + 64) Frac.full suffixBs ∗
          BlockInfo b bm ∗
          StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
          StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗
          StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp) _F),
      WP prog cfg ext n
        (.running (.stmt (.expr (.assign .eq (.arrow (.var "settings") "glitch_ratelim_burst") (.lit 1000 .i32))))
          envSw [] m2 os2
          (.stmts
            [.expr (.assign .eq (.arrow (.var "settings") "glitch_ratelim_rate") (.lit 33 .i32)),
             .caseStmt 2 .nop, .caseStmt 1 .nop,
             .expr (.assign .eq (.arrow (.var "settings") "max_field_section_size")
               (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u64 .ULL) (.lit 62 .i32))) (.lit 1 .i32)))),
             .expr (.assign .eq (.arrow (.var "settings") "qpack_encoder_max_dtable_capacity") (.lit 4096 .i32)),
             .breakStmt]
            (.blockEnd envBody [bLen]
              (.switchCont (.stmts [] (.blockEnd envParams [bSet, bVer]
                (.callFrame _env _blks .void settingsTU_fn_nghttp3_settings_default_versioned.body _fs _ctx _k))))))) _Φ := by
    intro bLen bVer bSet envSw envBody envParams hlookSet suffixBs hSufEq hsz64 hlim64 hStIn
    have hz16 : zeroBytes 16 = zeroBytes 8 ++ zeroBytes 8 := by decide
    have hsplit16 : PointsToRaw b (o + 48) Frac.full (zeroBytes 16) ⊢
        PointsToRaw b (o + 48) Frac.full (zeroBytes 8) ∗ PointsToRaw b (o + 56) Frac.full (zeroBytes 8) := by
      rw [hz16]
      simpa [zeroBytes, Nat.add_assoc] using (PointsToRaw_append b (o + 48) Frac.full (zeroBytes 8) (zeroBytes 8)).mp
    have hStA : PCMSt m2 (StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        BlockInfo b bm ∗ PointsToRaw b (o + 48) Frac.full (zeroBytes 8) ∗
        (PointsToRaw b o Frac.full (zeroBytes 48) ∗
         PointsToRaw b (o + 56) Frac.full (zeroBytes 8) ∗
         PointsToRaw b (o + 64) Frac.full suffixBs ∗
         StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
         StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗ pemp)) _F :=
      hStIn.conseq ((psep_mono_right (psep_mono_left hsplit16)).trans (by pcm_cancel))
    refine wp_write_settings_u64_lit (foff := 48) (kNat := 1000)
      hflBurstT rfl rfl rfl (by decide) (by decide) hlookSet hrw hal (by omega) (by omega) (by decide) hStA ?_
    intro m3 hSt3
    refine WP.of_det rfl ?_
    have hStB : PCMSt m3 (StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        BlockInfo b bm ∗ PointsToRaw b (o + 56) Frac.full (zeroBytes 8) ∗
        (PointsToRaw b o Frac.full (zeroBytes 48) ∗
         PointsToRaw b (o + 48) Frac.full burstBytes ∗
         PointsToRaw b (o + 64) Frac.full suffixBs ∗
         StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
         StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗ pemp)) _F :=
      hSt3.conseq (by pcm_cancel)
    refine wp_write_settings_u64_lit (foff := 56) (kNat := 33)
      hflRateT rfl rfl rfl (by decide) (by decide) hlookSet hrw hal (by omega) (by omega) (by decide) hStB ?_
    intro m4 hSt4
    -- Fall through `case 2: nop`, `case 1: nop` into `max_field_section_size`
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    -- Split `zeroBytes 48` into `[0..24)` + `[24..48)`, merge `[24..48) ++ burst ++ rate ++ suffix`
    have hz48 : zeroBytes 48 = zeroBytes 24 ++ zeroBytes 24 := by decide
    have hsplit48 : PointsToRaw b o Frac.full (zeroBytes 48) ⊢
        PointsToRaw b o Frac.full (zeroBytes 24) ∗ PointsToRaw b (o + 24) Frac.full (zeroBytes 24) := by
      rw [hz48]; simpa [zeroBytes] using (PointsToRaw_append b o Frac.full (zeroBytes 24) (zeroBytes 24)).mp
    have hMergeTail : PointsToRaw b (o + 24) Frac.full (zeroBytes 24) ∗
        PointsToRaw b (o + 48) Frac.full burstBytes ∗
        PointsToRaw b (o + 56) Frac.full rateBytes ∗
        PointsToRaw b (o + 64) Frac.full suffixBs ⊢
        PointsToRaw b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes ++ rateBytes ++ suffixBs) := by
      have h1 : PointsToRaw b (o + 24) Frac.full (zeroBytes 24) ∗ PointsToRaw b (o + 48) Frac.full burstBytes ⊢
          PointsToRaw b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes) := by
        simpa [zeroBytes, Nat.add_assoc] using (PointsToRaw_append b (o + 24) Frac.full (zeroBytes 24) burstBytes).mpr
      have h2 : PointsToRaw b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes) ∗ PointsToRaw b (o + 56) Frac.full rateBytes ⊢
          PointsToRaw b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes ++ rateBytes) := by
        have hl32 : (zeroBytes 24 ++ burstBytes).length = 32 := by decide
        simpa [hl32, Nat.add_assoc] using (PointsToRaw_append b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes) rateBytes).mpr
      have h3 : PointsToRaw b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes ++ rateBytes) ∗ PointsToRaw b (o + 64) Frac.full suffixBs ⊢
          PointsToRaw b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes ++ rateBytes ++ suffixBs) := by
        have hlen40 : 24 + (zeroBytes 24 ++ burstBytes ++ rateBytes).length = 64 := by decide
        have h := (PointsToRaw_append b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes ++ rateBytes) suffixBs).mpr
        rwa [Nat.add_assoc, hlen40] at h
      calc _ ⊢ ((PointsToRaw b (o + 24) Frac.full (zeroBytes 24) ∗ PointsToRaw b (o + 48) Frac.full burstBytes) ∗
              PointsToRaw b (o + 56) Frac.full rateBytes) ∗ PointsToRaw b (o + 64) Frac.full suffixBs := by pcm_cancel
        _ ⊢ (PointsToRaw b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes) ∗ PointsToRaw b (o + 56) Frac.full rateBytes) ∗
              PointsToRaw b (o + 64) Frac.full suffixBs := psep_mono_left (psep_mono_left h1)
        _ ⊢ PointsToRaw b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes ++ rateBytes) ∗
              PointsToRaw b (o + 64) Frac.full suffixBs := psep_mono_left h2
        _ ⊢ _ := h3
    have hStTail : PCMSt m4 (PointsToRaw b o Frac.full (zeroBytes 24) ∗
        PointsToRaw b (o + 24) Frac.full (zeroBytes 24 ++ burstBytes ++ rateBytes ++ suffixBs) ∗
        BlockInfo b bm ∗
        StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
        StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗
        StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp) _F :=
      hSt4.conseq (by
        calc _ ⊢ PointsToRaw b o Frac.full (zeroBytes 48) ∗
              ((PointsToRaw b (o + 48) Frac.full burstBytes ∗ PointsToRaw b (o + 56) Frac.full rateBytes ∗
                PointsToRaw b (o + 64) Frac.full suffixBs) ∗
               BlockInfo b bm ∗
               StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
               StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗
               StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp) := by pcm_cancel
          _ ⊢ (PointsToRaw b o Frac.full (zeroBytes 24) ∗ PointsToRaw b (o + 24) Frac.full (zeroBytes 24)) ∗ _ :=
              psep_mono_left hsplit48
          _ ⊢ PointsToRaw b o Frac.full (zeroBytes 24) ∗
              (PointsToRaw b (o + 24) Frac.full (zeroBytes 24) ∗ PointsToRaw b (o + 48) Frac.full burstBytes ∗
               PointsToRaw b (o + 56) Frac.full rateBytes ∗ PointsToRaw b (o + 64) Frac.full suffixBs) ∗
              (BlockInfo b bm ∗
               StackSlot prog.tags bLen sizeTy (.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt))) ∗
               StackSlot prog.tags bVer (.int .i32) (.int .i32 ver) ∗
               StackSlot prog.tags bSet (.ptr settingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp) := by pcm_cancel
          _ ⊢ _ := psep_mono_right (psep_mono_left hMergeTail))
    exact htail_finish hlookSet m4 (zeroBytes 24 ++ burstBytes ++ rateBytes ++ suffixBs) hSufEq hStTail
  -- 4. Dispatch switch on `ver.toInt ∈ [1, 2, 3, 4]`
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
  rcases hver with hv1 | hv2 | hv3 | hv4
  · -- ver = 1 (len = 34, case 1 at idx 5 → drop 6)
    have hveq : ver = BitVec.ofInt 32 1 := int32_eq_of_toInt hv1 (by omega) (by omega)
    subst hveq
    refine wp_switch_drop 6 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    have hz34 : zeroBytes 34 = zeroBytes 24 ++ zeroBytes 10 := by decide
    have hSt10 := hSt2d.conseq (by
      have hs : PointsToRaw b o Frac.full (zeroBytes 34) ⊢
          PointsToRaw b o Frac.full (zeroBytes 24) ∗ PointsToRaw b (o + 24) Frac.full (zeroBytes 10) := by
        rw [hz34]; simpa [zeroBytes] using (PointsToRaw_append b o Frac.full (zeroBytes 24) (zeroBytes 10)).mp
      exact (psep_mono_left hs).trans (psep_assoc _ _ _).mp)
    refine htail_finish ?_ m2 (zeroBytes 10) (by decide) hSt10
    rfl
  · -- ver = 2 (len = 48, case 2 at idx 4 → drop 5)
    have hveq : ver = BitVec.ofInt 32 2 := int32_eq_of_toInt hv2 (by omega) (by omega)
    subst hveq
    refine wp_switch_drop 5 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    have hz48 : zeroBytes 48 = zeroBytes 24 ++ zeroBytes 24 := by decide
    have hSt24 := hSt2d.conseq (by
      have hs : PointsToRaw b o Frac.full (zeroBytes 48) ⊢
          PointsToRaw b o Frac.full (zeroBytes 24) ∗ PointsToRaw b (o + 24) Frac.full (zeroBytes 24) := by
        rw [hz48]; simpa [zeroBytes] using (PointsToRaw_append b o Frac.full (zeroBytes 24) (zeroBytes 24)).mp
      exact (psep_mono_left hs).trans (psep_assoc _ _ _).mp)
    refine htail_finish ?_ m2 (zeroBytes 24) (by decide) hSt24
    rfl
  · -- ver = 3 (len = 64, case 3 at idx 1 → drop 2)
    have hveq : ver = BitVec.ofInt 32 3 := int32_eq_of_toInt hv3 (by omega) (by omega)
    subst hveq
    refine wp_switch_drop 2 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    have hz64 : zeroBytes 64 = zeroBytes 48 ++ zeroBytes 16 := by decide
    have hSt64 := hSt2d.conseq (by
      have hs : PointsToRaw b o Frac.full (zeroBytes 64) ⊢
          PointsToRaw b o Frac.full (zeroBytes 48) ∗ PointsToRaw b (o + 48) Frac.full (zeroBytes 16) ∗
          PointsToRaw b (o + 64) Frac.full [] := by
        have hnil : PointsToRaw b (o + 64) Frac.full [] ⊣⊢ pemp := PointsToRaw_nil b (o + 64) Frac.full
        rw [hz64]
        refine (PointsToRaw_append b o Frac.full (zeroBytes 48) (zeroBytes 16)).mp.trans ?_
        simp only [zeroBytes, List.length_replicate]
        exact psep_mono_right ((psep_emp_right _).mpr.trans (psep_mono_right hnil.mpr))
      exact (psep_mono_left hs).trans ((psep_assoc _ _ _).mp.trans (psep_mono_right (psep_assoc _ _ _).mp)))
    refine hv34_body ?_ [] (by decide) (by simpa [settingsLen] using hsz) (by simpa [settingsLen] using hlim) hSt64
    rfl
  · -- ver = 4 (len = 72, case 4 at idx 0 → drop 1)
    have hveq : ver = BitVec.ofInt 32 4 := int32_eq_of_toInt hv4 (by omega) (by omega)
    subst hveq
    refine wp_switch_drop 1 rfl ?_; dsimp only [List.drop]
    refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
    have hz72 : zeroBytes 72 = (zeroBytes 48 ++ zeroBytes 16) ++ zeroBytes 8 := by decide
    have hSt72 := hSt2d.conseq (by
      have hs : PointsToRaw b o Frac.full (zeroBytes 72) ⊢
          PointsToRaw b o Frac.full (zeroBytes 48) ∗ PointsToRaw b (o + 48) Frac.full (zeroBytes 16) ∗
          PointsToRaw b (o + 64) Frac.full (zeroBytes 8) := by
        rw [hz72]
        refine (PointsToRaw_append b o Frac.full (zeroBytes 48 ++ zeroBytes 16) (zeroBytes 8)).mp.trans ?_
        refine (psep_mono_left (PointsToRaw_append b o Frac.full (zeroBytes 48) (zeroBytes 16)).mp).trans ?_
        simp only [zeroBytes, List.length_append, List.length_replicate]
        exact (psep_assoc _ _ _).mp
      exact (psep_mono_left hs).trans ((psep_assoc _ _ _).mp.trans (psep_mono_right (psep_assoc _ _ _).mp)))
    have h4len : settingsLen (BitVec.ofInt 32 4).toInt = 72 := by decide
    refine hv34_body ?_ (zeroBytes 8) (by decide) (by rw [h4len] at hsz; omega)
      (by rw [h4len] at hlim; omega) hSt72
    rfl

/-! ## 4. `settings_copy`, `nghttp3_settings_convert_to_latest`, `nghttp3_settings_convert_to_old` -/

def settingsCopySpec : PCMFnSpec where
  paramTys := [.ptr settingsTy, .ptr (.const_ settingsTy), .int .i32]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × List MemByte
  pre := fun g args =>
    let (bd, oD, bs, oS, q, ver, srcBytes) := g
    ⌜args = [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)), .int .i32 ver] ∧
      ver.toInt ∈ ([1, 2, 3] : List Int) ∧
      srcBytes.length = settingsLen ver.toInt ∧
      oD + settingsLen ver.toInt < ptrDiffLimit ∧ oS + settingsLen ver.toInt < ptrDiffLimit⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ oD + settingsLen ver.toInt ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜oS + settingsLen ver.toInt ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    Uninit bd oD (settingsLen ver.toInt) ∗
    PointsToRaw bs oS q srcBytes
  post := fun g _ rv =>
    let (bd, oD, bs, oS, q, ver, srcBytes) := g
    ⌜rv = .void⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ oD + settingsLen ver.toInt ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜oS + settingsLen ver.toInt ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    PointsToRaw bd oD Frac.full srcBytes ∗
    PointsToRaw bs oS q srcBytes

theorem settings_copy_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hSLValid : PCMFnValid prog cfg ext n "nghttp3_settingslen_version" settingslenVersionSpec)
    (hprotoSL : prog.fnProtos "nghttp3_settingslen_version" = some (sizeTy, [.int .i32], false))
    (hfnMemcpy : prog.fns "memcpy" = none)
    (hprotoMemcpy : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTy], false))
    (hlookSL : (prog.fnStatics "settings_copy" ++ prog.globalEnv).lookup "nghttp3_settingslen_version" = none)
    (hlookMemcpy : (prog.fnStatics "settings_copy" ++ prog.globalEnv).lookup "memcpy" = none)
    (henumSL : enumConst? prog.tags "nghttp3_settingslen_version" = none)
    (henumMemcpy : enumConst? prog.tags "memcpy" = none)
    (hextMemcpy : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out) :
    PCMBodyValid prog cfg ext n "settings_copy" settingsTU_fn_settings_copy settingsCopySpec := by
  pcm_enter
  rcases _g with ⟨bd, oD, bs, oS, q, ver, srcBytes⟩
  have ⟨⟨hargs, hver, hlen, hlimD, hlimS⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha34 with ha3; injection ha3 with _ ha3'
  rw [ha3'] at _hSt; subst ha1 ha2
  have hne4 : ver.toInt ≠ 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
    rcases hver with h | h | h <;> omega
  have hver4 : ver.toInt ∈ ([1, 2, 3, 4] : List Int) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hver ⊢
    rcases hver with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hpos : 0 < srcBytes.length := by
    rw [hlen]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
    rcases hver with h | h | h <;> rw [h] <;> decide
  have hne4_bv : ver ≠ BitVec.ofInt 32 4 := fun h => hne4 (by rw [h]; decide)
  -- Step past `if (settings_version != 4) { } else { __assert_fail(...); }` into `memcpy(dest, src, nghttp3_settingslen_version(settings_version))`
  pcm_steps
  · -- Call `nghttp3_settingslen_version(settings_version)` inside `memcpy` arg 3
    have hcoSL : coerceCallArgs _m settingslenVersionSpec.paramTys settingslenVersionSpec.variadic
        [(.int .i32 ver, (CTy.int .i32).decay)] = some [.int .i32 ver] := by
      simp [settingslenVersionSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, ofIntCast]
      congr 1; exact BitVec.ofInt_toInt
    refine WP.call_args_pcm (S := settingslenVersionSpec) ver hSLValid rfl hcoSL
      (_hSt.conseq (psep_pure_intro_left ⟨rfl, hver4⟩ (Entails.refl _)))
      trivial ?_
    intro rvSL m1 os1 hSt1Raw _
    dsimp only [settingslenVersionSpec] at hSt1Raw
    obtain ⟨hrvSL, hSt1⟩ := hSt1Raw.elim_pure_left
    clear hSt1Raw; subst hrvSL
    -- Now call `memcpy(dest, src, BitVec.ofNat 64 (settingsLen ver.toInt))`
    have hlen_lt : srcBytes.length < 2 ^ 64 := by have := ptrDiffLimit_val; omega
    have hcoMC : coerceCallArgs m1 (ngMemcpySpec sizeTy).paramTys (ngMemcpySpec sizeTy).variadic
        (([] ++ [(.ptr bd (Int64.ofInt (oD : Int)), (CTy.ptr settingsTy).decay)] ++
          [(.ptr bs (Int64.ofInt (oS : Int)), (CTy.ptr (.const_ settingsTy)).decay)]) ++
          [(.int .u64 (BitVec.ofNat 64 (settingsLen ver.toInt)), settingslenVersionSpec.retTy)]) =
        some [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)),
              .int .u64 (BitVec.ofNat 64 srcBytes.length)] := by
      rw [hlen]
      simp [ngMemcpySpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, ofIntCast]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (hlen ▸ hlen_lt)]
    have hStPreMC := pcmConseqRight hSt1
      (C := (ngMemcpySpec sizeTy).pre (bd, oD, bs, oS, q, srcBytes)
        [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)),
         .int .u64 (BitVec.ofNat 64 srcBytes.length)]) (by
      dsimp only [ngMemcpySpec]
      rw [← hlen] at hlimD hlimS ⊢
      have hp : ([Val.ptr bd (Int64.ofInt (oD : Int)), Val.ptr bs (Int64.ofInt (oS : Int)),
          Val.int .u64 (BitVec.ofNat 64 srcBytes.length)] : List Val) =
          [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)),
           .int .u64 (BitVec.ofNat 64 srcBytes.length)] ∧
          0 < srcBytes.length ∧ oD + srcBytes.length < ptrDiffLimit ∧ oS + srcBytes.length < ptrDiffLimit :=
        ⟨rfl, hpos, hlimD, hlimS⟩
      exact psep_pure_intro_left hp (Entails.refl _))
    refine WP.call_args_pcm (S := ngMemcpySpec sizeTy) (bd, oD, bs, oS, q, srcBytes)
      (ngMemcpy_valid hfnMemcpy hextMemcpy n) rfl hcoMC hStPreMC trivial ?_
    intro rvMC m2 os2 hSt2Raw _
    dsimp only [ngMemcpySpec] at hSt2Raw
    obtain ⟨hrvMC, _hSt⟩ := (hSt2Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hSt2Raw; subst hrvMC
    pcm_steps
    rw [← hlen]
    exact Entails.refl _
  · simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr
    exact absurd (int32_eq_of_toInt (by omega) (by omega) (by omega)) hne4_bv

def settingsConvertToOldSpec : PCMFnSpec where
  paramTys := [.int .i32, .ptr settingsTy, .ptr (.const_ settingsTy)]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × List MemByte
  pre := fun g args =>
    let (bd, oD, bs, oS, q, ver, srcBytes) := g
    ⌜args = [.int .i32 ver, .ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int))] ∧
      ver.toInt ∈ ([1, 2, 3] : List Int) ∧
      srcBytes.length = settingsLen ver.toInt ∧
      oD + settingsLen ver.toInt < ptrDiffLimit ∧ oS + settingsLen ver.toInt < ptrDiffLimit⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ oD + settingsLen ver.toInt ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜oS + settingsLen ver.toInt ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    Uninit bd oD (settingsLen ver.toInt) ∗
    PointsToRaw bs oS q srcBytes
  post := fun g _ rv =>
    let (bd, oD, bs, oS, q, ver, srcBytes) := g
    ⌜rv = .void⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ oD + settingsLen ver.toInt ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜oS + settingsLen ver.toInt ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    PointsToRaw bd oD Frac.full srcBytes ∗
    PointsToRaw bs oS q srcBytes

theorem settings_convert_to_old_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hCopyValid : PCMFnValid prog cfg ext n "settings_copy" settingsCopySpec)
    (hprotoCopy : prog.fnProtos "settings_copy" = some (.void, [.ptr settingsTy, .ptr (.const_ settingsTy), .int .i32], false))
    (hlookCopy : (prog.fnStatics "nghttp3_settings_convert_to_old" ++ prog.globalEnv).lookup "settings_copy" = none)
    (henumCopy : enumConst? prog.tags "settings_copy" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_settings_convert_to_old"
      settingsTU_fn_nghttp3_settings_convert_to_old settingsConvertToOldSpec := by
  pcm_enter
  rcases _g with ⟨bd, oD, bs, oS, q, ver, srcBytes⟩
  have ⟨⟨hargs, hver, hlen, hlimD, hlimS⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha1 with _ ha1'; injection ha23 with ha2 ha34; injection ha34 with ha3
  rw [ha1'] at _hSt; subst ha2 ha3
  have hne4 : ver ≠ BitVec.ofInt 32 4 := by
    intro h; subst h; simp at hver
  pcm_steps
  · have hco : coerceCallArgs _m settingsCopySpec.paramTys settingsCopySpec.variadic
        (([] ++ [(.ptr bd (Int64.ofInt (oD : Int)), (CTy.ptr settingsTy).decay)] ++
          [(.ptr bs (Int64.ofInt (oS : Int)), (CTy.ptr (.const_ settingsTy)).decay)]) ++
          [(.int .i32 ver, (CTy.int .i32).decay)]) =
        some [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)), .int .i32 ver] := by
      simp [settingsCopySpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, ofIntCast]
      congr 1; exact BitVec.ofInt_toInt
    have hStPreCopy := pcmConseqRight _hSt (C := settingsCopySpec.pre (bd, oD, bs, oS, q, ver, srcBytes)
        [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)), .int .i32 ver]) (by
      dsimp only [settingsCopySpec]
      exact psep_pure_intro_left ⟨rfl, hver, hlen, hlimD, hlimS⟩ (Entails.refl _))
    refine WP.call_args_pcm (S := settingsCopySpec) (bd, oD, bs, oS, q, ver, srcBytes)
      hCopyValid rfl hco hStPreCopy trivial ?_
    intro rv m1 os1 hStC _
    dsimp only [settingsCopySpec] at hStC
    obtain ⟨hrv, _hSt⟩ := (hStC.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hStC; subst hrv
    pcm_steps
  · simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr
    exact absurd (int32_eq_of_toInt (by omega) (by omega) (by omega)) hne4

def settingsConvertToLatestSpec : PCMFnSpec where
  paramTys := [.ptr settingsTy, .int .i32, .ptr (.const_ settingsTy)]
  retTy := .ptr (.const_ settingsTy)
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × BlockMeta × Frac × BitVec 32 × List MemByte
  pre := fun g args =>
    let (bd, oD, bmD, bs, oS, bmS, q, ver, srcBytes) := g
    ⌜args = [.ptr bd (Int64.ofInt (oD : Int)), .int .i32 ver, .ptr bs (Int64.ofInt (oS : Int))] ∧
      ver.toInt ∈ ([1, 2, 3, 4] : List Int) ∧
      srcBytes.length = settingsLen ver.toInt ∧
      bmD.perm = .rw ∧ (bmD.baseAddr.toNat + oD) % 8 = 0 ∧
      oD + 72 ≤ bmD.size ∧ oD + 72 < ptrDiffLimit ∧
      oS + settingsLen ver.toInt ≤ bmS.size ∧ oS + settingsLen ver.toInt < ptrDiffLimit⌝ ∗
    BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
    Uninit bd oD 72 ∗ PointsToRaw bs oS q srcBytes
  post := fun g _ rv =>
    let (bd, oD, bmD, bs, oS, bmS, q, ver, srcBytes) := g
    if ver.toInt = 4 then
      ⌜rv = .ptr bs (Int64.ofInt (oS : Int))⌝ ∗
      BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
      Uninit bd oD 72 ∗ PointsToRaw bs oS q srcBytes
    else
      ⌜rv = .ptr bd (Int64.ofInt (oD : Int))⌝ ∗
      BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
      PointsToRaw bd oD Frac.full (srcBytes ++ (settingsDefaultBytes 4).drop (settingsLen ver.toInt)) ∗
      PointsToRaw bs oS q srcBytes

theorem settings_convert_to_latest_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hDefValid : PCMFnValid prog cfg ext n "nghttp3_settings_default_versioned" settingsDefaultVersionedSpec)
    (hprotoDef : prog.fnProtos "nghttp3_settings_default_versioned" = some (.void, [.int .i32, .ptr settingsTy], false))
    (hCopyValid : PCMFnValid prog cfg ext n "settings_copy" settingsCopySpec)
    (hprotoCopy : prog.fnProtos "settings_copy" = some (.void, [.ptr settingsTy, .ptr (.const_ settingsTy), .int .i32], false))
    (hlookDef : (prog.fnStatics "nghttp3_settings_convert_to_latest" ++ prog.globalEnv).lookup "nghttp3_settings_default_versioned" = none)
    (hlookCopy : (prog.fnStatics "nghttp3_settings_convert_to_latest" ++ prog.globalEnv).lookup "settings_copy" = none)
    (henumDef : enumConst? prog.tags "nghttp3_settings_default_versioned" = none)
    (henumCopy : enumConst? prog.tags "settings_copy" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_settings_convert_to_latest"
      settingsTU_fn_nghttp3_settings_convert_to_latest settingsConvertToLatestSpec := by
  pcm_enter
  rcases _g with ⟨bd, oD, bmD, bs, oS, bmS, q, ver, srcBytes⟩
  have ⟨⟨hargs, hver, hlen, hrwD, halD, hszD, hlimD, hszS, hlimS⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha2 with _ ha2'; injection ha34 with ha3
  rw [ha2'] at _hSt; subst ha1 ha3
  by_cases hv4 : ver.toInt = 4
  · -- V4 passthrough: returns `src` directly
    have hveq : ver = BitVec.ofInt 32 4 := int32_eq_of_toInt hv4 (by omega) (by omega)
    subst hveq
    pcm_steps
  · -- V1..V3 upgrade: `nghttp3_settings_default_versioned(4, dest); settings_copy(dest, src, ver); return dest;`
    have hne4_bv : ver ≠ BitVec.ofInt 32 4 := fun h => hv4 (by rw [h]; decide)
    have hne4_eq : (ver == BitVec.ofInt 32 4) = false := beq_false_of_ne hne4_bv
    have hver3 : ver.toInt ∈ ([1, 2, 3] : List Int) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hver ⊢
      rcases hver with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact False.elim (hv4 h)
    have hlenLe72 : settingsLen ver.toInt ≤ 72 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hver3
      rcases hver3 with h | h | h <;> rw [h] <;> decide
    pcm_steps
    · -- Impossible branch `settings_version == 4`
      simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits, hv4] at _hbr
    -- Call `nghttp3_settings_default_versioned(4, dest)`
    have hcoDef : coerceCallArgs _m settingsDefaultVersionedSpec.paramTys settingsDefaultVersionedSpec.variadic
        (([] ++ [(.int .i32 (BitVec.ofInt 32 4), (CTy.int .i32).decay)]) ++
          [(.ptr bd (Int64.ofInt (oD : Int)), (CTy.ptr settingsTy).decay)]) =
        some [.int .i32 (BitVec.ofInt 32 4), .ptr bd (Int64.ofInt (oD : Int))] := by
      simp [settingsDefaultVersionedSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, ofIntCast]
      rfl
    have hStPreDef := pcmConseqRightSplit _hSt
      (C1 := settingsDefaultVersionedSpec.pre (BitVec.ofInt 32 4, bd, oD, bmD)
        [.int .i32 (BitVec.ofInt 32 4), .ptr bd (Int64.ofInt (oD : Int))])
      (C2 := BlockInfo bs bmS ∗ PointsToRaw bs oS q srcBytes) (by
      dsimp only [settingsDefaultVersionedSpec]
      have hp : ([Val.int .i32 (BitVec.ofInt 32 4), Val.ptr bd (Int64.ofInt (oD : Int))] : List Val) =
          [.int .i32 (BitVec.ofInt 32 4), .ptr bd (Int64.ofInt (oD : Int))] ∧
          (BitVec.ofInt 32 4).toInt ∈ ([1, 2, 3, 4] : List Int) ∧
          bmD.perm = .rw ∧ (bmD.baseAddr.toNat + oD) % 8 = 0 ∧
          oD + settingsLen (BitVec.ofInt 32 4).toInt ≤ bmD.size ∧
          oD + settingsLen (BitVec.ofInt 32 4).toInt < ptrDiffLimit :=
        ⟨rfl, by decide, hrwD, halD, by simpa [settingsLen] using hszD, by simpa [settingsLen] using hlimD⟩
      exact (psep_pure_intro_left hp (Entails.refl _)).trans (by pcm_cancel))
    refine WP.call_args_pcm (S := settingsDefaultVersionedSpec) (BitVec.ofInt 32 4, bd, oD, bmD)
      hDefValid rfl hcoDef hStPreDef trivial ?_
    intro rvDef m1 os1 hStDefRaw _
    dsimp only [settingsDefaultVersionedSpec] at hStDefRaw
    obtain ⟨hrvDef, _hSt⟩ := (hStDefRaw.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hStDefRaw; subst hrvDef
    -- Split `PointsToRaw bd oD full (settingsDefaultBytes 4)` at `k = settingsLen ver.toInt`
    pcm_steps
    have hcoCopy : coerceCallArgs m1 settingsCopySpec.paramTys settingsCopySpec.variadic
        (([] ++ [(.ptr bd (Int64.ofInt (oD : Int)), (CTy.ptr settingsTy).decay)] ++
          [(.ptr bs (Int64.ofInt (oS : Int)), (CTy.ptr (.const_ settingsTy)).decay)]) ++
          [(.int .i32 ver, (CTy.int .i32).decay)]) =
        some [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)), .int .i32 ver] := by
      simp [settingsCopySpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, ofIntCast]
      congr 1; exact BitVec.ofInt_toInt
    have hSplitDef : PointsToRaw bd oD Frac.full (settingsDefaultBytes 4) ⊢
        Uninit bd oD (settingsLen ver.toInt) ∗
        PointsToRaw bd (oD + settingsLen ver.toInt) Frac.full ((settingsDefaultBytes 4).drop (settingsLen ver.toInt)) := by
      have hlen4 : (settingsDefaultBytes 4).length = 72 := by decide
      have hsp := (pointsToRaw_split_prefix (b := bd) (o := oD) (q := Frac.full) (settingsDefaultBytes 4)
        (settingsLen ver.toInt) (by omega)).mp
      have hU : PointsToRaw bd oD Frac.full ((settingsDefaultBytes 4).take (settingsLen ver.toInt)) ⊢
          Uninit bd oD (settingsLen ver.toInt) :=
        pexists_intro _ (psep_pure_intro_left (List.length_take_of_le (by omega)) (Entails.refl _))
      exact hsp.trans (psep_mono_left hU)
    have hRot1 : ∀ {S : PProp},
        (BlockInfo bd bmD ∗ PointsToRaw bd oD Frac.full (settingsDefaultBytes 4)) ∗
          (BlockInfo bs bmS ∗ PointsToRaw bs oS q srcBytes) ∗ S ⊢
        S ∗ (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
          PointsToRaw bd oD Frac.full (settingsDefaultBytes 4) ∗ PointsToRaw bs oS q srcBytes) :=
      fun {_} => by pcm_cancel
    have hStPreCopy2 := pcmConseqRightSplit
      (_hSt.conseq (by
        have h4 : (BitVec.ofInt 32 4).toInt = 4 := rfl
        rw [h4]
        exact hRot1))
      (C1 := settingsCopySpec.pre (bd, oD, bs, oS, q, ver, srcBytes)
        [.ptr bd (Int64.ofInt (oD : Int)), .ptr bs (Int64.ofInt (oS : Int)), .int .i32 ver])
      (C2 := BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
        PointsToRaw bd (oD + settingsLen ver.toInt) Frac.full ((settingsDefaultBytes 4).drop (settingsLen ver.toInt))) (by
      dsimp only [settingsCopySpec]
      have hBD : BlockInfo bd bmD ⊢ pexists fun bm => ⌜bm.perm = .rw ∧ oD + settingsLen ver.toInt ≤ bm.size⌝ ∗ BlockInfo bd bm :=
        pexists_intro bmD (psep_pure_intro_left ⟨hrwD, by omega⟩ (Entails.refl _))
      have hBS : BlockInfo bs bmS ⊢ pexists fun bm => ⌜oS + settingsLen ver.toInt ≤ bm.size⌝ ∗ BlockInfo bs bm :=
        pexists_intro bmS (psep_pure_intro_left hszS (Entails.refl _))
      have hdD := duplicable_dup (BlockInfo bd bmD)
      have hdS := duplicable_dup (BlockInfo bs bmS)
      calc BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ PointsToRaw bd oD Frac.full (settingsDefaultBytes 4) ∗ PointsToRaw bs oS q srcBytes
          ⊢ (BlockInfo bd bmD ∗ BlockInfo bd bmD) ∗ (BlockInfo bs bmS ∗ BlockInfo bs bmS) ∗
            (Uninit bd oD (settingsLen ver.toInt) ∗
             PointsToRaw bd (oD + settingsLen ver.toInt) Frac.full ((settingsDefaultBytes 4).drop (settingsLen ver.toInt))) ∗
            PointsToRaw bs oS q srcBytes :=
              psep_mono hdD (psep_mono hdS (psep_mono_left hSplitDef))
        _ ⊢ (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ Uninit bd oD (settingsLen ver.toInt) ∗ PointsToRaw bs oS q srcBytes) ∗
            (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
             PointsToRaw bd (oD + settingsLen ver.toInt) Frac.full ((settingsDefaultBytes 4).drop (settingsLen ver.toInt))) := by pcm_cancel
        _ ⊢ _ := psep_mono_left (psep_pure_intro_left ⟨rfl, hver3, hlen, by omega, hlimS⟩ (psep_mono hBD (psep_mono_left hBS))))
    refine WP.call_args_pcm (S := settingsCopySpec) (bd, oD, bs, oS, q, ver, srcBytes)
      hCopyValid rfl hcoCopy hStPreCopy2 trivial ?_
    intro rvCopy m2 os2 hSt2Raw _
    dsimp only [settingsCopySpec] at hSt2Raw
    obtain ⟨hrvCopy, hSt2a⟩ := (hSt2Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hSt2Raw; subst hrvCopy
    obtain ⟨bmD', hSt2b⟩ := PCMSt.elim_exists_sep (hSt2a.conseq (psep_assoc _ _ _).mp)
    obtain ⟨_, hSt2c⟩ := (hSt2b.conseq (psep_assoc _ _ _).mp).elim_pure_left
    have hSt2d := pcmDropLeft hSt2c
    obtain ⟨bmS', hSt2e⟩ := PCMSt.elim_exists_sep (hSt2d.conseq (psep_assoc _ _ _).mp)
    obtain ⟨_, hSt2f⟩ := (hSt2e.conseq (psep_assoc _ _ _).mp).elim_pure_left
    have hDrop := pcmDropLeft hSt2f
    have hApp : PointsToRaw bd oD Frac.full srcBytes ∗
        PointsToRaw bd (oD + settingsLen ver.toInt) Frac.full ((settingsDefaultBytes 4).drop (settingsLen ver.toInt)) ⊢
        PointsToRaw bd oD Frac.full (srcBytes ++ (settingsDefaultBytes 4).drop (settingsLen ver.toInt)) := by
      simpa [hlen] using (PointsToRaw_append bd oD Frac.full srcBytes ((settingsDefaultBytes 4).drop (settingsLen ver.toInt))).mpr
    have hMergeFin : ∀ {S : PProp},
        (PointsToRaw bd oD Frac.full srcBytes ∗ PointsToRaw bs oS q srcBytes) ∗
          (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
           PointsToRaw bd (oD + settingsLen ver.toInt) Frac.full ((settingsDefaultBytes 4).drop (settingsLen ver.toInt))) ∗ S ⊢
        PointsToRaw bd oD Frac.full (srcBytes ++ (settingsDefaultBytes 4).drop (settingsLen ver.toInt)) ∗
          PointsToRaw bs oS q srcBytes ∗ BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ S := by
      intro S
      calc (PointsToRaw bd oD Frac.full srcBytes ∗ PointsToRaw bs oS q srcBytes) ∗
            (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗
             PointsToRaw bd (oD + settingsLen ver.toInt) Frac.full ((settingsDefaultBytes 4).drop (settingsLen ver.toInt))) ∗ S
          ⊢ (PointsToRaw bd oD Frac.full srcBytes ∗
             PointsToRaw bd (oD + settingsLen ver.toInt) Frac.full ((settingsDefaultBytes 4).drop (settingsLen ver.toInt))) ∗
            (PointsToRaw bs oS q srcBytes ∗ BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ S) := by pcm_cancel
        _ ⊢ _ := psep_mono_left hApp
    have _hSt := hDrop.conseq hMergeFin
    pcm_steps
    simp only [hv4, ↓reduceIte]
    exact psep_pure_intro_left trivial (by pcm_cancel)

/-! ## 5. Bridge `nghttp3_settings_default_versioned` to `Nghttp3.Spec.Goal.safety` -/

private theorem settingsDefaultPost_of_raw {tags : TypeEnv} {m' : Mem} {b : BlockId} {o : Nat}
    {ver : Int32} {F : Heaplet}
    (hver : ver.toInt ∈ ([1, 2, 3, 4] : List Int))
    (hlim : o + settingsLen ver.toInt < ptrDiffLimit)
    (hmb : ∃ blk, m'.blocks b = some blk ∧ (blk.baseAddr.toNat + o) % 8 = 0)
    (hs : PCMSt m' (PointsToRaw b o Frac.full (settingsDefaultBytes ver.toInt)) F)
    (hflMax : fieldLayout? tags (.structTy "nghttp3_settings") "max_field_section_size" = some (0, u64sTy))
    (hflMaxD : fieldLayout? tags (.structTy "nghttp3_settings") "qpack_max_dtable_capacity" = some (8, sizeTy))
    (hflEncD : fieldLayout? tags (.structTy "nghttp3_settings") "qpack_encoder_max_dtable_capacity" = some (16, sizeTy))
    (hflBlk : fieldLayout? tags (.structTy "nghttp3_settings") "qpack_blocked_streams" = some (24, sizeTy))
    (hflConn : fieldLayout? tags (.structTy "nghttp3_settings") "enable_connect_protocol" = some (32, u8sTy))
    (hflH3 : fieldLayout? tags (.structTy "nghttp3_settings") "h3_datagram" = some (33, u8sTy))
    (hflOrig : fieldLayout? tags (.structTy "nghttp3_settings") "origin_list" =
      some (40, .ptr (.const_ (.typedef "nghttp3_vec" (.structTy "nghttp3_vec")))))
    (hflBurst : fieldLayout? tags (.structTy "nghttp3_settings") "glitch_ratelim_burst" = some (48, u64sTy))
    (hflRate : fieldLayout? tags (.structTy "nghttp3_settings") "glitch_ratelim_rate" = some (56, u64sTy))
    (hflStrat : fieldLayout? tags (.structTy "nghttp3_settings") "qpack_indexing_strat" = some (64, qpackStratTy)) :
    SettingsDefaultPost tags m' ver (.ptr b (Int64.ofInt (o : Int))) := by
  obtain ⟨blk, hb, hal⟩ := hmb
  have hpos : 0 < (settingsDefaultBytes ver.toInt).length := by
    rw [settingsDefaultBytes_len]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
    rcases hver with h | h | h | h <;> rw [h] <;> decide
  have hrd := PCMSt.readBytes (hs := hs.conseq (psep_emp_right _).mpr) hpos
  rw [settingsDefaultBytes_len] at hrd
  have hlo : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt (by omega)
  have hreadFldInt : ∀ {fld : String} {foff : Nat} {fty : CTy} {k : IntKind} {val : BitVec k.bits},
      fieldLayout? tags (.structTy "nghttp3_settings") fld = some (foff, fty) →
      fty.unqual = .int k ∨ fty.unqual = .enumTy "nghttp3_qpack_indexing_strat" true →
      fty.unqual.intKind? = some k →
      foff % k.align = 0 →
      k.align ∣ 8 →
      foff + k.bytes ≤ settingsLen ver.toInt →
      Mem.decodeInt k (((settingsDefaultBytes ver.toInt).drop foff).take k.bytes) = some val →
      readField? tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp3_settings" fld = some (.int k val) := by
    intro fld foff fty k val hfl hty hki hfa hka hkn hdec
    have hsub := readBytes_subslice hrd hlim hkn
    have hoffE : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (foff : Int)) =
        Int64.ofInt ((o + foff : Nat) : Int) := by rw [hlo, Int.natCast_add]
    have halK : Mem.isAligned blk (Int64.ofInt ((o + foff : Nat) : Int)) k.align = true := by
      unfold Mem.isAligned
      rw [int64_ofNat_toInt (by omega), Int.toNat_natCast]
      have hposA : 0 < k.align := by cases k <;> decide
      have hmod : (blk.baseAddr.toNat + (o + foff)) % k.align = 0 := by
        cases k <;> dsimp only [IntKind.align, IntKind.bytes, IntKind.bits] at hfa ⊢ <;> omega
      have hnn : (0 : Int) ≤ ((o + foff : Nat) : Int) := Int.natCast_nonneg _
      simp only [hposA, hmod, hnn, decide_true, beq_self_eq_true, Bool.and_self]
    unfold readField? readVal
    simp only [hfl, bind, Option.bind]
    rw [hoffE, hb]
    rcases hty with hu | hu
    · rw [hu]; dsimp only
      simp only [CTy.intKind?, CTy.unqual, halK, guard_true, hsub, hdec, pure, Pure.pure]
    · rw [hu] at hki ⊢; dsimp only at hki ⊢
      simp only [CTy.intKind?, CTy.unqual, Option.some.injEq] at hki
      subst hki
      simp only [CTy.intKind?, CTy.unqual, halK, guard_true, hsub, hdec, pure, Pure.pure]
  have hreadOrig : 48 ≤ settingsLen ver.toInt →
      ((settingsDefaultBytes ver.toInt).drop 40).take 8 = List.replicate 8 (.byte 0) →
      readField? tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp3_settings" "origin_list" = some .null := by
    intro h48 hzero8
    have hsub := readBytes_subslice hrd hlim (k := 40) (n := 8) (by omega)
    rw [hzero8] at hsub
    have hoffE : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + ((40 : Nat) : Int)) =
        Int64.ofInt ((o + 40 : Nat) : Int) := by rw [hlo, Int.natCast_add]
    have hal8 : Mem.isAligned blk (Int64.ofInt ((o + 40 : Nat) : Int)) 8 = true := by
      unfold Mem.isAligned; rw [int64_ofNat_toInt (by omega), Int.toNat_natCast]
      have hmod : (blk.baseAddr.toNat + (o + 40)) % 8 = 0 := by omega
      have hnn : (0 : Int) ≤ ((o + 40 : Nat) : Int) := Int.natCast_nonneg _
      simp only [hmod, hnn, show (0 : Nat) < 8 from by decide, decide_true, beq_self_eq_true, Bool.and_self]
    have hdecNull : Mem.decodePtr (List.replicate 8 (.byte 0)) = some .null := by decide
    unfold readField? readVal
    simp only [hflOrig, bind, Option.bind]
    rw [hoffE]; dsimp only [CTy.unqual]
    rw [hb]
    simp only [hal8, guard_true, hsub, hdecNull, pure, Pure.pure]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
  unfold SettingsDefaultPost
  rcases hver with hv | hv | hv | hv
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => by omega, fun h => by omega, fun h => by omega⟩
    · exact hreadFldInt hflMax (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflEncD (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflMaxD (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflBlk (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflConn (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflH3 (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => hreadOrig (by rw [hv]; decide) (by rw [hv]; decide), fun h => by omega, fun h => by omega⟩
    · exact hreadFldInt hflMax (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflEncD (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflMaxD (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflBlk (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflConn (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflH3 (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => hreadOrig (by rw [hv]; decide) (by rw [hv]; decide), fun _ => ⟨?_, ?_⟩, fun h => by omega⟩
    · exact hreadFldInt hflMax (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflEncD (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflMaxD (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflBlk (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflConn (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflH3 (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflBurst (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflRate (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => hreadOrig (by rw [hv]; decide) (by rw [hv]; decide), fun _ => ⟨?_, ?_⟩, fun _ => ?_⟩
    · exact hreadFldInt hflMax (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflEncD (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflMaxD (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflBlk (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflConn (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflH3 (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflBurst (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflRate (Or.inl rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)
    · exact hreadFldInt hflStrat (Or.inr rfl) rfl (by decide) (by decide) (by rw [hv]; decide) (by rw [hv]; decide)

private theorem int64_ofInt_toInt_toNat' {x : Int64} (h : 0 ≤ x.toInt) :
    Int64.ofInt (x.toInt.toNat : Int) = x := by
  rw [Int.toNat_of_nonneg h]
  rcases x with ⟨⟨bv⟩⟩
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
  congr 2; exact BitVec.ofInt_toInt

private theorem wp_of_callState_void {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {s : RunState} {f : String} {S : PCMFnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {env : Env} {m : Mem} {os : OSState}
    {g : S.ghost} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop .void)))
    (hValid : PCMFnValid prog cfg ext n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hs : PCMSt m (S.pre g args) F)
    (hpreOS : S.preOS g args os)
    (hk : ∀ rv m' os', PCMSt m' (S.post g args rv) F → S.postOS g args os rv os' → Φ .void m' os') :
    WP prog cfg ext n s Φ := by
  refine WP.call g hd hValid hsig hco (hs.conseq (psep_emp_right _).mpr) hpreOS ?_
  intro rv m' os' hsPost hpostOS
  have hΦ := hk rv m' os' (hsPost.conseq (psep_emp_right _).mp) hpostOS
  have hfs : m'.freeStack [] = m' := freeStack_nil m'
  refine WP.of_det (s' := .returned .void m' os') ?_ (WP.ret hΦ)
  unfold stepDet; simp [Cont.topRetTy, CTy.isVoid, CTy.unqual, unwindReturn, hfs]

private theorem wp_of_callState_ret {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {s : RunState} {f : String} {S : PCMFnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {env : Env} {m : Mem} {os : OSState} {rt : CTy}
    {g : S.ghost} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop rt)))
    (hValid : PCMFnValid prog cfg ext n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hs : PCMSt m (S.pre g args) F)
    (hpreOS : S.preOS g args os)
    (hnv : rt.isVoid = false)
    (hk : ∀ rv m' os', PCMSt m' (S.post g args rv) F → S.postOS g args os rv os' →
      ∃ cv, castVal m' rt rv = some cv ∧ Φ cv m' os') :
    WP prog cfg ext n s Φ := by
  refine WP.call g hd hValid hsig hco (hs.conseq (psep_emp_right _).mpr) hpreOS ?_
  intro rv m' os' hsPost hpostOS
  obtain ⟨cv, hcv, hΦ⟩ := hk rv m' os' (hsPost.conseq (psep_emp_right _).mp) hpostOS
  have hfs : m'.freeStack [] = m' := freeStack_nil m'
  refine WP.of_det (s' := .returned cv m' os') ?_ (WP.ret hΦ)
  unfold stepDet; simp [Cont.topRetTy, hnv, hcv, unwindReturn, hfs]

private theorem blockInfo_meta_of_blocks {m : Mem} {b : BlockId} {bm : BlockMeta} {F : Heaplet} {blk : Block}
    (hs : PCMSt m (BlockInfo b bm) F) (hb : m.blocks b = some blk) :
    BlockMeta.ofBlock blk = bm := by
  obtain ⟨_, rfl, hcF, hv⟩ := hs
  exact (((Heaplet.ValidIn.op_iff hcF).mp hv).1.2.1 b bm (by simp [Heaplet.metaOnly])).2 blk hb

theorem settings_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c} (hc : c ∈ Lib.Settings.settingsTUContracts)
    {m} (kept : GlobalsKept os0.errnoBlk m0 m) {os args}
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp3_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
          rv = .ptr b 0) ∧ ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨hfDef, hpDef, hfSL, hpSL, hfCopy, hpCopy, hfLat, hpLat, hfOld, hpOld⟩,
    ⟨hfMemset, hpMemset, hfMemcpy, hpMemcpy, hfUnreach, hfAssert, hstat, hgenv, henum⟩,
    ⟨hszS, halS, hflMax, hflMaxD, hflEncD, hflBlk, hflConn, hflH3, hflOrig, hflBurst, hflRate, hflStrat⟩⟩ := settings_link hi
  have hextMemset : ∀ args m os out, ngExtNoAlloc "memset" args m os out ↔ Libc.ExtStep "memset" args m os out := by
    intro args m os out
    have h := restrictExt_mem Libc.ExtStep ["memcpy", "memset", "free"] (f := "memset") (by decide)
    change restrictExt Libc.ExtStep ["memcpy", "memset", "free"] "memset" args m os out ↔ _
    rw [h]
  have hextMemcpy : ∀ args m os out, ngExtNoAlloc "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out := by
    intro args m os out
    have h := restrictExt_mem Libc.ExtStep ["memcpy", "memset", "free"] (f := "memcpy") (by decide)
    change restrictExt Libc.ExtStep ["memcpy", "memset", "free"] "memcpy" args m os out ↔ _
    rw [h]
  have hSLValid : ∀ i, PCMFnValid prog strict ngExtNoAlloc i "nghttp3_settingslen_version" settingslenVersionSpec :=
    fun i => PCMBodyValid.to_fnValid hfSL ⟨rfl, rfl, rfl⟩
      (fun j => settingslen_version_body (n := j) hszS halS hflH3 hflOrig hflRate) i
  have hDefValidAll : ∀ i, PCMFnValid prog strict ngExtNoAlloc i "nghttp3_settings_default_versioned" settingsDefaultVersionedSpec :=
    fun i => PCMBodyValid.to_fnValid hfDef ⟨rfl, rfl, rfl⟩
      (fun j => settings_default_versioned_body (n := j) (hSLValid j) hpSL hfMemset hpMemset
        (by rw [hstat, hgenv]; rfl) (by rw [hstat, hgenv]; rfl)
        (henum _ (by decide)) (henum _ (by decide)) hextMemset hflMax hflEncD hflBurst hflRate) i
  have hCopyValid : ∀ i, PCMFnValid prog strict ngExtNoAlloc i "settings_copy" settingsCopySpec :=
    fun i => PCMBodyValid.to_fnValid hfCopy ⟨rfl, rfl, rfl⟩
      (fun j => settings_copy_body (n := j) (hSLValid j) hpSL hfMemcpy hpMemcpy
        (by rw [hstat, hgenv]; rfl) (by rw [hstat, hgenv]; rfl)
        (henum _ (by decide)) (henum _ (by decide)) hextMemcpy) i
  have hctUnreach : CalleeTerminates prog strict Libc.ExtStep "nghttp3_unreachable_fail" :=
    calleeTerminates_ext hfUnreach (libcExtStep_total "nghttp3_unreachable_fail")
  have hctAssert : CalleeTerminates prog strict Libc.ExtStep "__assert_fail" :=
    calleeTerminates_ext hfAssert (libcExtStep_total "__assert_fail")
  have hctMemcpy : CalleeTerminates prog strict Libc.ExtStep "memcpy" :=
    calleeTerminates_ext hfMemcpy (libcExtStep_total "memcpy")
  have hctMemset : CalleeTerminates prog strict Libc.ExtStep "memset" :=
    calleeTerminates_ext hfMemset (libcExtStep_total "memset")
  have hctSL : CalleeTerminates prog strict Libc.ExtStep "nghttp3_settingslen_version" :=
    calleeTerminates_internal (fun s => s == "nghttp3_unreachable_fail") hfSL (by decide)
      (by intro p hp; simp [settingsTU_fn_nghttp3_settingslen_version] at hp; subst hp; rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl))
      (fun g hg => by simp at hg; subst hg; exact hctUnreach)
  have hctDef : CalleeTerminates prog strict Libc.ExtStep "nghttp3_settings_default_versioned" :=
    calleeTerminates_internal (fun s => s == "nghttp3_settingslen_version" || s == "memset") hfDef (by decide)
      (by intro p hp; simp [settingsTU_fn_nghttp3_settings_default_versioned] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with rfl | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with rfl | rfl <;> rfl))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact hctSL; exact hctMemset)
  have hctCopy : CalleeTerminates prog strict Libc.ExtStep "settings_copy" :=
    calleeTerminates_internal (fun s => s == "__assert_fail" || s == "memcpy" || s == "nghttp3_settingslen_version")
      hfCopy (by decide)
      (by intro p hp; simp [settingsTU_fn_settings_copy] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with (rfl | rfl) | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with (rfl | rfl) | rfl <;> rfl))
      (fun g hg => by simp at hg; rcases hg with (rfl | rfl) | rfl; exact hctAssert; exact hctMemcpy; exact hctSL)
  change c ∈ [nghttp3_settings_default_versioned_contract, nghttp3_settings_convert_to_latest_contract,
    nghttp3_settings_convert_to_old_contract, nghttp3_settingslen_version_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · rcases args with _ | ⟨verArg, _ | ⟨pArg, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨verBV, rfl⟩ := hty (.int .i32) verArg (List.Mem.head _)
    have hcall : ∃ s, callState prog env m os "nghttp3_settings_default_versioned" [.int .i32 verBV, pArg] = some s := by
      unfold callState; rw [hpDef]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨hver, ⟨b, off, blk, rfl, hb, hrw, hin⟩, ⟨b2, off2, blk2, heq2, hb2, hal2⟩, hdisj⟩ := hpre
    injection heq2 with hbEq hoffEq; subst hbEq hoffEq
    rw [hb, Option.some.injEq] at hb2; subst hb2
    obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
    have hlim : off.toInt.toNat + settingsLen verBV.toInt < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
    have hoff_eq : Int64.ofInt (off.toInt.toNat : Int) = off := int64_ofInt_toInt_toNat' hlo
    have halNat : (blk.baseAddr.toNat + off.toInt.toNat) % 8 = 0 := by
      unfold Mem.isAligned at hal2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal2
      exact hal2.2
    have hallow : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_settings_default_versioned"
        (.fnPtr .void [.int .i32, .ptr settingsTy] false)
        [(.int .i32 verBV, .void), (.ptr b off, .void)]
        [] .returnVal env [] m os (.stop .void)) := by
      unfold callState at hcall; rw [hpDef] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.int .i32, .ptr settingsTy] false
        [(.int .i32 verBV, .void), (.ptr b off, .void)] =
        some [.int .i32 verBV, .ptr b (Int64.ofInt (off.toInt.toNat : Int))] := by
      rw [hoff_eq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
    have hsInit := of_frameHalf_fullSlice (allowed := writes [.ptr b off]) hallow hb hhi
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (BlockInfo b (BlockMeta.ofBlock blk) ∗
            PointsToRaw b off.toInt.toNat Frac.full (settingsDefaultBytes verBV.toInt))
            (frameHalfPCM m (writes [.ptr b off])) ∧
          rv = .void) := by
      intro n
      have hDefValid := PCMBodyValid.to_fnValid hfDef ⟨rfl, rfl, rfl⟩
        (fun i => settings_default_versioned_body (n := i) (hSLValid i) hpSL hfMemset hpMemset
          (by rw [hstat, hgenv]; rfl) (by rw [hstat, hgenv]; rfl)
          (henum _ (by decide)) (henum _ (by decide)) hextMemset hflMax hflEncD hflBurst hflRate) n
      have hverI : verBV.toInt ∈ ([1, 2, 3, 4] : List Int) := hver
      have hsInit' : PCMSt m (settingsDefaultVersionedSpec.pre (verBV, b, off.toInt.toNat, BlockMeta.ofBlock blk)
          [.int .i32 verBV, .ptr b (Int64.ofInt (off.toInt.toNat : Int))])
          (frameHalfPCM m (writes [.ptr b off])) :=
        hsInit.intro_pure_left ⟨rfl, hverI, hrw, halNat, hhi, hlim⟩
      refine wp_of_callState_void hd hDefValid rfl hco hsInit' trivial ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_left; subst hrv
      exact ⟨hsPost', rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hctMemset : CalleeTerminates prog strict Libc.ExtStep "memset" :=
      calleeTerminates_ext hfMemset (libcExtStep_total "memset")
    have hctSL : CalleeTerminates prog strict Libc.ExtStep "nghttp3_settingslen_version" := by
      refine calleeTerminates_internal (fun s => s == "nghttp3_unreachable_fail") hfSL (by decide)
        (by intro p hp; simp [settingsTU_fn_nghttp3_settingslen_version] at hp; subst hp; rfl)
        (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
        (fun g hg => henum g (by simp at hg; subst hg; rfl))
        (fun g hg => by simp at hg; subst hg; exact hctUnreach)
    have hterm := terminatesSafely_of_safe_call
      (fun s => s == "nghttp3_settingslen_version" || s == "memset")
      hd hfDef (by decide)
      (by intro p hp; simp [settingsTU_fn_nghttp3_settings_default_versioned] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with rfl | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with rfl | rfl <;> rfl))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact hctSL; exact hctMemset)
      hsafe
    refine ⟨hsafe, hterm, ?_⟩
    intro rv m' os' hstar
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hpos : 0 < (settingsDefaultBytes verBV.toInt).length := by
      rw [settingsDefaultBytes_len]
      have hver' : verBV.toInt ∈ ([1, 2, 3, 4] : List Int) := hver
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hver'
      rcases hver' with h | h | h | h <;> rw [h] <;> decide
    have hmb' : ∃ blk', m'.blocks b = some blk' ∧ (blk'.baseAddr.toNat + off.toInt.toNat) % 8 = 0 := by
      have hrb := PCMSt.readBytes (hs := hsPCM.drop_left.conseq (psep_emp_right _).mpr) hpos
      unfold Mem.readBytes at hrb
      cases hb' : m'.blocks b with
      | none => rw [hb'] at hrb; cases hrb
      | some blk' =>
        have hbm' := blockInfo_meta_of_blocks hsPCM.drop_right hb'
        refine ⟨blk', rfl, ?_⟩
        have hbase : blk'.baseAddr = blk.baseAddr := congrArg BlockMeta.baseAddr hbm'
        rw [hbase]; exact halNat
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := by
      intro bx blkx hb0 hne hgk
      have hnot : ¬ writes [.ptr b off] bx := by
        rintro ⟨q, hq, hpb⟩
        rw [List.mem_singleton] at hq; subst hq
        exact hdisj bx hpb ⟨blkx, hb0, hne, hgk⟩
      have hpres := kept bx blkx hb0 hne hgk
      exact (hfr.1 bx (by simp [hpres]) hnot).trans hpres
    have hdistinct : nghttp3_settings_default_versioned_contract.fnName ≠ "nghttp3_version" := by decide
    refine ⟨fun h => (hdistinct h).elim, rfl, ?_, hfr, hkept'⟩
    rw [← hoff_eq]
    exact settingsDefaultPost_of_raw hver hlim hmb' hsPCM.drop_left
      hflMax hflMaxD hflEncD hflBlk hflConn hflH3 hflOrig hflBurst hflRate hflStrat
  · -- nghttp3_settings_convert_to_latest
    rcases args with _ | ⟨destArg, _ | ⟨verArg, _ | ⟨srcArg, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨(verBV : BitVec 32), rfl⟩ := hty (.int .i32) verArg (List.Mem.tail _ (List.Mem.head _))
    have hvInt : (Int32.ofBitVec verBV).toInt = verBV.toInt := Int32.toInt_ofBitVec verBV
    obtain ⟨⟨hloV, hhiV⟩, ⟨⟨bd, od, blkD, rfl, hbD, hrwD, hinD, halD⟩, hdisj⟩, ⟨bs, os_, srcBs, rfl, hrdS⟩, hsep⟩ := hpre
    rw [hvInt] at hrdS hsep
    have hver : verBV.toInt ∈ ([1, 2, 3, 4] : List Int) := by
      have h1 := Int32.le_iff_toInt_le.mp hloV; have h2 := Int32.le_iff_toInt_le.mp hhiV
      rw [hvInt, show (1 : Int32).toInt = 1 from by decide] at h1
      rw [hvInt, show (4 : Int32).toInt = 4 from by decide] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hcall : ∃ s, callState prog env m os "nghttp3_settings_convert_to_latest"
        [.ptr bd od, .int .i32 verBV, .ptr bs os_] = some s := by
      unfold callState; rw [hpLat]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    rw [hszS] at hinD; rw [halS] at halD
    obtain ⟨hloD, hhiD⟩ := inBounds_iff.mp hinD
    have hlimD : od.toInt.toNat + 72 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiD blkD.sizeLt
    have hodEq : Int64.ofInt (od.toInt.toNat : Int) = od := int64_ofInt_toInt_toNat hloD
    have halNat : (blkD.baseAddr.toNat + od.toInt.toNat) % 8 = 0 := by
      unfold Mem.isAligned at halD; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halD; exact halD.2
    have hallow : writes [.ptr bd od] bd := ⟨.ptr bd od, List.Mem.head _, rfl⟩
    obtain ⟨blkS, hbS, hloS, hhiS, hlenS, hsPair⟩ :=
      of_frameHalf_sep_full_and_half (allowed := writes [.ptr bd od]) hsep hallow hbD hloD hhiD hrdS
    have hlimS : os_.toInt.toNat + settingsLen verBV.toInt < ptrDiffLimit := Nat.lt_of_le_of_lt hhiS blkS.sizeLt
    have hosEq : Int64.ofInt (os_.toInt.toNat : Int) = os_ := int64_ofInt_toInt_toNat hloS
    have hd : stepDet prog strict s = some (.callFn "nghttp3_settings_convert_to_latest"
        (.fnPtr (.ptr (.const_ settingsTy)) [.ptr settingsTy, .int .i32, .ptr (.const_ settingsTy)] false)
        [(.ptr bd od, .void), (.int .i32 verBV, .void), (.ptr bs os_, .void)]
        [] .returnVal env [] m os (.stop (.ptr (.const_ settingsTy)))) := by
      unfold callState at hcall; rw [hpLat] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr settingsTy, .int .i32, .ptr (.const_ settingsTy)] false
        [(.ptr bd od, .void), (.int .i32 verBV, .void), (.ptr bs os_, .void)] =
        some [.ptr bd (Int64.ofInt (od.toInt.toNat : Int)), .int .i32 verBV,
              .ptr bs (Int64.ofInt (os_.toInt.toNat : Int))] := by
      rw [hodEq, hosEq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
      exact congrArg (Val.int .i32) BitVec.ofInt_toInt
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m'
            (if verBV.toInt = 4 then pemp
             else PointsToRaw bd od.toInt.toNat Frac.full
               (srcBs ++ (settingsDefaultBytes 4).drop (settingsLen verBV.toInt)))
            (frameHalfPCM m (writes [.ptr bd od])) ∧
          rv = (if verBV.toInt = 4 then .ptr bs os_ else .ptr bd od)) := by
      intro n
      have hLatValid := PCMBodyValid.to_fnValid hfLat ⟨rfl, rfl, rfl⟩
        (fun i => settings_convert_to_latest_body (n := i) (hDefValidAll i) hpDef (hCopyValid i) hpCopy
          (by rw [hstat, hgenv]; rfl) (by rw [hstat, hgenv]; rfl)
          (henum _ (by decide)) (henum _ (by decide))) n
      have hsInit : PCMSt m (settingsConvertToLatestSpec.pre
          (bd, od.toInt.toNat, BlockMeta.ofBlock blkD, bs, os_.toInt.toNat, BlockMeta.ofBlock blkS,
           Frac.half, verBV, srcBs)
          [.ptr bd (Int64.ofInt (od.toInt.toNat : Int)), .int .i32 verBV,
           .ptr bs (Int64.ofInt (os_.toInt.toNat : Int))])
          (frameHalfPCM m (writes [.ptr bd od])) :=
        (hsPair.conseq (by pcm_cancel)).intro_pure_left
          ⟨rfl, hver, hlenS, hrwD, halNat, hhiD, hlimD, hhiS, hlimS⟩
      refine wp_of_callState_ret hd hLatValid rfl hco hsInit trivial rfl ?_
      intro rv m' os' hsPost _
      dsimp only [settingsConvertToLatestSpec] at hsPost
      by_cases hv4 : verBV.toInt = 4
      · simp only [hv4, ↓reduceIte] at hsPost
        obtain ⟨rfl, hs'⟩ := hsPost.elim_pure_left
        rw [hosEq]
        exact ⟨.ptr bs os_, rfl, by simp only [hv4, ↓reduceIte]; exact (hs'.conseq (psep_emp_left _).mpr).drop_right,
          by simp only [hv4, ↓reduceIte]⟩
      · simp only [hv4, ↓reduceIte] at hsPost
        obtain ⟨rfl, hs'⟩ := hsPost.elim_pure_left
        rw [hodEq]
        refine ⟨.ptr bd od, rfl, ?_, by simp only [hv4, ↓reduceIte]⟩
        simp only [hv4, ↓reduceIte]
        exact (hs'.conseq (show _ ⊢ PointsToRaw bd od.toInt.toNat Frac.full
          (srcBs ++ (settingsDefaultBytes 4).drop (settingsLen verBV.toInt)) ∗
          (BlockInfo bd (BlockMeta.ofBlock blkD) ∗ BlockInfo bs (BlockMeta.ofBlock blkS) ∗
           PointsToRaw bs os_.toInt.toNat Frac.half srcBs) by pcm_cancel)).drop_right
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call
      (fun s => s == "nghttp3_settings_default_versioned" || s == "settings_copy")
      hd hfLat (by decide)
      (by intro p hp; simp [settingsTU_fn_nghttp3_settings_convert_to_latest] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with rfl | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with rfl | rfl <;> rfl))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact hctDef; exact hctCopy) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun bx blkx hb0 hne hgk => by
      have hnot : ¬ writes [.ptr bd od] bx := by
        rintro ⟨q, hq, hqb⟩; rw [List.mem_singleton] at hq; subst hq
        exact hdisj bx hqb ⟨blkx, hb0, hne, hgk⟩
      have hpres := kept bx blkx hb0 hne hgk
      exact (hfr.1 bx (by simp [hpres]) hnot).trans hpres
    have htyRet : ValHasCTy nghttp3_settings_convert_to_latest_contract.retTy
        (if verBV.toInt = 4 then .ptr bs os_ else .ptr bd od) := by
      split <;> exact Or.inr ⟨_, _, rfl⟩
    refine ⟨fun h => absurd h (by decide), htyRet, ?_, hfr, hkept'⟩
    dsimp only [nghttp3_settings_convert_to_latest_contract]
    refine ⟨fun h4 => ?_, fun hne4 => ?_⟩
    · have hv4 : verBV.toInt = 4 := by
        have h := congrArg Int32.toInt h4
        rw [hvInt] at h; exact h
      simp only [hv4, ↓reduceIte]
    · have hvne4 : verBV.toInt ≠ 4 := fun h => hne4 (by
        have : verBV = BitVec.ofInt 32 4 := int32_eq_of_toInt h (by omega) (by omega)
        subst this; decide)
      simp only [hvne4, ↓reduceIte] at hsPCM ⊢
      refine ⟨trivial, ?_⟩
      intro b1 o1 b2 o2 bs0 heq1 heq2 hrd0
      rw [hvInt] at hrd0 ⊢
      injection heq1 with h1 h2; subst h1 h2
      injection heq2 with h3 h4; subst h3 h4
      rw [hrdS] at hrd0; injection hrd0 with hbsEq; subst hbsEq
      have hlenFull : (srcBs ++ (settingsDefaultBytes 4).drop (settingsLen verBV.toInt)).length = 72 := by
        rw [List.length_append, List.length_drop, hlenS, settingsDefaultBytes_len]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
        rcases hver with h | h | h | h <;> rw [h] <;> decide
      have hrdOut := PCMSt.readBytes (hs := hsPCM.conseq (psep_emp_right _).mpr) (by rw [hlenFull]; decide)
      have hle72 : settingsLen verBV.toInt ≤ 72 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
        rcases hver with h | h | h | h <;> rw [h] <;> decide
      have hsub := readBytes_subslice (k := 0) (n := settingsLen verBV.toInt) hrdOut (by omega) (by rw [hlenFull]; omega)
      simp only [Nat.add_zero, List.drop_zero, List.take_append_of_le_length (by omega : settingsLen verBV.toInt ≤ srcBs.length),
        List.take_of_length_le (by omega : srcBs.length ≤ settingsLen verBV.toInt)] at hsub
      rwa [hodEq] at hsub
  · -- nghttp3_settings_convert_to_old
    rcases args with _ | ⟨verArg, _ | ⟨destArg, _ | ⟨srcArg, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨verBV, rfl⟩ := hty (.int .i32) verArg (List.Mem.head _)
    have hvInt : (Int32.ofBitVec verBV).toInt = verBV.toInt := Int32.toInt_ofBitVec verBV
    obtain ⟨⟨hloV, hhiV⟩, ⟨⟨bd, od, blkD, rfl, hbD, hrwD, hinD⟩, hdisj⟩, ⟨bs, os_, srcBs, rfl, hrdS⟩, hsep⟩ := hpre
    rw [hvInt] at hinD hrdS hsep
    have hver : verBV.toInt ∈ ([1, 2, 3] : List Int) := by
      have h1 := Int32.le_iff_toInt_le.mp hloV; have h2 := Int32.le_iff_toInt_le.mp hhiV
      have hv : (Int32.ofBitVec verBV).toInt = verBV.toInt := Int32.toInt_ofBitVec verBV
      rw [hv, show (1 : Int32).toInt = 1 from by decide] at h1
      rw [hv, show (3 : Int32).toInt = 3 from by decide] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hcall : ∃ s, callState prog env m os "nghttp3_settings_convert_to_old"
        [.int .i32 verBV, .ptr bd od, .ptr bs os_] = some s := by
      unfold callState; rw [hpOld]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨hloD, hhiD⟩ := inBounds_iff.mp hinD
    have hlimD : od.toInt.toNat + settingsLen verBV.toInt < ptrDiffLimit := Nat.lt_of_le_of_lt hhiD blkD.sizeLt
    have hodEq : Int64.ofInt (od.toInt.toNat : Int) = od := int64_ofInt_toInt_toNat hloD
    have hallow : writes [.ptr bd od] bd := ⟨.ptr bd od, List.Mem.head _, rfl⟩
    obtain ⟨blkS, hbS, hloS, hhiS, hlenS, hsPair⟩ :=
      of_frameHalf_sep_full_and_half (allowed := writes [.ptr bd od]) hsep hallow hbD hloD hhiD hrdS
    have hlimS : os_.toInt.toNat + settingsLen verBV.toInt < ptrDiffLimit := Nat.lt_of_le_of_lt hhiS blkS.sizeLt
    have hosEq : Int64.ofInt (os_.toInt.toNat : Int) = os_ := int64_ofInt_toInt_toNat hloS
    have hd : stepDet prog strict s = some (.callFn "nghttp3_settings_convert_to_old"
        (.fnPtr .void [.int .i32, .ptr settingsTy, .ptr (.const_ settingsTy)] false)
        [(.int .i32 verBV, .void), (.ptr bd od, .void), (.ptr bs os_, .void)]
        [] .returnVal env [] m os (.stop .void)) := by
      unfold callState at hcall; rw [hpOld] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.int .i32, .ptr settingsTy, .ptr (.const_ settingsTy)] false
        [(.int .i32 verBV, .void), (.ptr bd od, .void), (.ptr bs os_, .void)] =
        some [.int .i32 verBV, .ptr bd (Int64.ofInt (od.toInt.toNat : Int)),
              .ptr bs (Int64.ofInt (os_.toInt.toNat : Int))] := by
      rw [hodEq, hosEq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (PointsToRaw bd od.toInt.toNat Frac.full srcBs)
            (frameHalfPCM m (writes [.ptr bd od])) ∧
          rv = .void) := by
      intro n
      have hOldValid := PCMBodyValid.to_fnValid hfOld ⟨rfl, rfl, rfl⟩
        (fun i => settings_convert_to_old_body (n := i) (hCopyValid i) hpCopy
          (by rw [hstat, hgenv]; rfl) (henum _ (by decide))) n
      have hBD : BlockInfo bd (BlockMeta.ofBlock blkD) ⊢
          pexists fun bm => ⌜bm.perm = .rw ∧ od.toInt.toNat + settingsLen verBV.toInt ≤ bm.size⌝ ∗ BlockInfo bd bm :=
        pexists_intro (BlockMeta.ofBlock blkD) (psep_pure_intro_left ⟨hrwD, hhiD⟩ (Entails.refl _))
      have hBS : BlockInfo bs (BlockMeta.ofBlock blkS) ⊢
          pexists fun bm => ⌜os_.toInt.toNat + settingsLen verBV.toInt ≤ bm.size⌝ ∗ BlockInfo bs bm :=
        pexists_intro (BlockMeta.ofBlock blkS) (psep_pure_intro_left hhiS (Entails.refl _))
      have hsInit : PCMSt m (settingsConvertToOldSpec.pre
          (bd, od.toInt.toNat, bs, os_.toInt.toNat, Frac.half, verBV, srcBs)
          [.int .i32 verBV, .ptr bd (Int64.ofInt (od.toInt.toNat : Int)),
           .ptr bs (Int64.ofInt (os_.toInt.toNat : Int))])
          (frameHalfPCM m (writes [.ptr bd od])) := by
        refine (hsPair.conseq ?_).intro_pure_left ⟨rfl, hver, hlenS, hlimD, hlimS⟩
        refine (show _ ⊢ BlockInfo bd (BlockMeta.ofBlock blkD) ∗
          (BlockInfo bs (BlockMeta.ofBlock blkS) ∗
           (Uninit bd od.toInt.toNat (settingsLen verBV.toInt) ∗ PointsToRaw bs os_.toInt.toNat Frac.half srcBs))
          by pcm_cancel).trans ?_
        exact psep_mono hBD (psep_mono_left hBS)
      refine wp_of_callState_void hd hOldValid rfl hco hsInit trivial ?_
      intro rv m' os' hsPost _
      obtain ⟨rfl, hs'⟩ := hsPost.elim_pure_left
      exact ⟨hs'.drop_left.drop_left.drop_right, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "__assert_fail" || s == "settings_copy")
      hd hfOld (by decide)
      (by intro p hp; simp [settingsTU_fn_nghttp3_settings_convert_to_old] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with rfl | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with rfl | rfl <;> rfl))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact hctAssert; exact hctCopy) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun bx blkx hb0 hne hgk => by
      have hnot : ¬ writes [.ptr bd od] bx := by
        rintro ⟨q, hq, hqb⟩; rw [List.mem_singleton] at hq; subst hq
        exact hdisj bx hqb ⟨blkx, hb0, hne, hgk⟩
      have hpres := kept bx blkx hb0 hne hgk
      exact (hfr.1 bx (by simp [hpres]) hnot).trans hpres
    refine ⟨fun h => absurd h (by decide), rfl, ?_, hfr, hkept'⟩
    intro b1 o1 b2 o2 bs0 heq1 heq2 hrd0
    rw [hvInt] at hrd0 ⊢
    injection heq1 with h1 h2; subst h1 h2
    injection heq2 with h3 h4; subst h3 h4
    rw [hrdS] at hrd0; injection hrd0 with hbsEq; subst hbsEq
    have hpos : 0 < srcBs.length := by
      rw [hlenS]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hver
      rcases hver with h | h | h <;> rw [h] <;> decide
    have hrdOut := PCMSt.readBytes (hs := hsPCM.conseq (psep_emp_right _).mpr) hpos
    rwa [hodEq, hlenS] at hrdOut
  · -- nghttp3_settingslen_version
    obtain ⟨verArg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨verBV, rfl⟩ := hty (.int .i32) verArg (List.Mem.head _)
    have hcall : ∃ s, callState prog env m os "nghttp3_settingslen_version" [.int .i32 verBV] = some s := by
      unfold callState; rw [hpSL]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hverMem : verBV.toInt ∈ ([1, 2, 3, 4] : List Int) := by
      have hlo : (1 : Int) ≤ verBV.toInt := by
        have h := Int32.le_iff_toInt_le.mp (show (1 : Int32) ≤ Int32.ofBitVec (verBV : BitVec 32) from hpre.1)
        have h1 : (1 : Int32).toInt = 1 := by decide
        have hv : (Int32.ofBitVec (verBV : BitVec 32)).toInt = verBV.toInt := Int32.toInt_ofBitVec (verBV : BitVec 32)
        rw [h1, hv] at h; exact h
      have hhi : verBV.toInt ≤ (4 : Int) := by
        have h := Int32.le_iff_toInt_le.mp (show Int32.ofBitVec (verBV : BitVec 32) ≤ (4 : Int32) from hpre.2)
        have h4 : (4 : Int32).toInt = 4 := by decide
        have hv : (Int32.ofBitVec (verBV : BitVec 32)).toInt = verBV.toInt := Int32.toInt_ofBitVec (verBV : BitVec 32)
        rw [h4, hv] at h; exact h
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hd : stepDet prog strict s = some (.callFn "nghttp3_settingslen_version"
        (.fnPtr sizeTy [.int .i32] false) [(.int .i32 verBV, .void)]
        [] .returnVal env [] m os (.stop sizeTy)) := by
      unfold callState at hcall; rw [hpSL] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.int .i32] false [(.int .i32 verBV, .void)] = some [.int .i32 verBV] := by
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧
          rv = .int .u64 (BitVec.ofNat 64 (settingsLen verBV.toInt))) := by
      intro n
      refine wp_of_callState_ret hd (hSLValid n) rfl hco
        (g := verBV) ((of_frameHalf_emp m (writes [])).intro_pure_only ⟨rfl, hverMem⟩) trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_only; subst hrv
      exact ⟨_, castVal_u64_id m' sizeTy rfl _, hsPost', rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "nghttp3_unreachable_fail") hd hfSL (by decide)
      (by intro p hp; simp [settingsTU_fn_nghttp3_settingslen_version] at hp; subst hp; rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl))
      (fun g hg => by simp at hg; subst hg; exact hctUnreach) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hfr0 : FramePreserved m m' (nghttp3_settingslen_version_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.int .i32 verBV]) :=
      ⟨fun b hb _ => hfr.1 b hb (by simp [writes]), fun b blk h1 h2 _ => hfr.2 b blk h1 h2 (by simp [writes])⟩
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun b blk hb0 hne hgk =>
      (hfr.1 b (by simp [kept b blk hb0 hne hgk]) (by simp [writes])).trans (kept b blk hb0 hne hgk)
    refine ⟨fun h => absurd h (by decide), ⟨_, rfl⟩, ?_, hfr0, hkept'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hverMem
    rcases hverMem with h | h | h | h <;>
      · have hbv : verBV = BitVec.ofInt 32 _ := int32_eq_of_toInt h (by omega) (by omega)
        subst hbv; dsimp only [nghttp3_settingslen_version_contract]; decide

end Nghttp3.Proof.Settings
