import VCGen.Call
import Libidn2.Proof.Common

set_option maxRecDepth 2000000

/-!
# Verified `SepLogic.PCM` Proofs for `gl/stat-time.c` & `gl/fseterr.c`

Proves all 6 public exports:
- `get_stat_atime_ns`, `get_stat_ctime_ns`, `get_stat_mtime_ns`,
  `get_stat_birthtime_ns`, `stat_time_normalize`
- `fseterr`
-/

namespace Libidn2.Proof.StatFseterr

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM VCGen.Call
open Libidn2.Spec Libidn2.Proof.PCM Libidn2.Proof.LoopFreeTerm Libidn2.Proof.Common

/-! ## 1. Concrete-Memory & Arrow Helpers -/

private theorem wp_arrow_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {o foff : Nat} {el fty : CTy} {fld : String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env}
    {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags el fld = some (foff, fty))
    (hlim : o < ptrDiffLimit)
    (hnext : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + foff : Nat) : Int)) fty) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int))) (CTy.ptr el).decay) (.arrowF .lval fld :: fs)) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hnext
  unfold stepExprPure
  simp only [CTy.decay, CTy.unqual, hfl, bind, Option.bind, int64_ofNat_toInt_lt hlim,
    ← Int.natCast_add, readPlace, pure]

private theorem decodeInt_go_bytes (bs : List UInt8) (acc shift : Nat) :
    ∃ n, Mem.decodeInt.go acc shift (bs.map MemByte.byte) = some n := by
  induction bs generalizing acc shift with
  | nil => exact ⟨acc, rfl⟩
  | cons u us ih => exact ih _ _

private theorem decodeInt_of_bytes {k : IntKind} {bs : List UInt8} (hlen : bs.length = k.bytes) :
    ∃ bv : BitVec k.bits, Mem.decodeInt k (bs.map MemByte.byte) = some bv := by
  unfold Mem.decodeInt
  obtain ⟨n, hn⟩ := decodeInt_go_bytes bs 0 0
  simp only [List.length_map, hlen, beq_self_eq_true, guard_true, bind, Option.bind, pure, Pure.pure, hn]
  exact ⟨BitVec.ofNat k.bits n, rfl⟩

private theorem encodeInt_i32_of_decodeInt {bs : List UInt8} {bv : BitVec 32}
    (hlen : bs.length = 4)
    (hdec : Mem.decodeInt .i32 (bs.map MemByte.byte) = some bv) :
    Mem.encodeInt .i32 bv = bs.map MemByte.byte := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hlen)
  unfold Mem.decodeInt at hdec
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, IntKind.bytes,
    IntKind.bits, beq_self_eq_true, guard_true, bind, Option.bind, pure, Pure.pure,
    Mem.decodeInt.go, Option.some.injEq] at hdec
  subst hdec
  have h0 : b0.toNat < 2 ^ 8 := b0.toBitVec.isLt
  have h1 : b1.toNat < 2 ^ 8 := b1.toBitVec.isLt
  have h2 : b2.toNat < 2 ^ 8 := b2.toBitVec.isLt
  have h3 : b3.toNat < 2 ^ 8 := b3.toBitVec.isLt
  let r : Nat := (((0 ||| b0.toNat <<< 0) ||| b1.toNat <<< 8) ||| b2.toNat <<< 16) ||| b3.toNat <<< 24
  have hr_bit : ∀ i, r.testBit i =
      if i < 8 then b0.toNat.testBit i
      else if i < 16 then b1.toNat.testBit (i - 8)
      else if i < 24 then b2.toNat.testBit (i - 16)
      else if i < 32 then b3.toNat.testBit (i - 24)
      else false := by
    intro i
    have hlt_b : ∀ (u : UInt8) (m : Nat), u.toNat < 2 ^ 8 → 8 ≤ m → u.toNat.testBit m = false :=
      fun u m hu hm => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) hm))
    simp only [r, Nat.testBit_or, Nat.zero_testBit, Nat.testBit_shiftLeft, Nat.sub_zero, Bool.false_or]
    by_cases hi8 : i < 8
    · simp [hi8, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · by_cases hi16 : i < 16
      · simp [hi8, hi16, hlt_b b0 i h0 (by omega), show 8 ≤ i by omega,
          show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
      · by_cases hi24 : i < 24
        · simp [hi8, hi16, hi24, hlt_b b0 i h0 (by omega), hlt_b b1 (i - 8) h1 (by omega),
            show 16 ≤ i by omega, show ¬(24 ≤ i) by omega]
        · by_cases hi32 : i < 32
          · simp [hi8, hi16, hi24, hi32, hlt_b b0 i h0 (by omega), hlt_b b1 (i - 8) h1 (by omega),
              hlt_b b2 (i - 16) h2 (by omega), show 24 ≤ i by omega]
          · simp [hi8, hi16, hi24, hi32, hlt_b b0 i h0 (by omega), hlt_b b1 (i - 8) h1 (by omega),
              hlt_b b2 (i - 16) h2 (by omega), hlt_b b3 (i - 24) h3 (by omega)]
  have hbyte : ∀ (k : Nat) (u : UInt8),
      (∀ j, j < 8 → r.testBit (8 * k + j) = u.toNat.testBit j) →
      UInt8.ofNat (((BitVec.ofNat 32 r).toNat >>> (8 * k)) % 256) = u := by
    intro k u hbits
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hmod8 : (((r % 2 ^ 32) >>> (8 * k)) % 256) % 2 ^ 8 = ((r % 2 ^ 32) >>> (8 * k)) % 2 ^ 8 :=
      Nat.mod_mod _ 256
    change (((r % 2 ^ 32) >>> (8 * k)) % 256) % 2 ^ 8 = u.toNat
    rw [hmod8]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < 8
    · by_cases hk32 : 8 * k + j < 32
      · simp [hj, hk32, hbits j hj]
      · have hzero := hr_bit (8 * k + j)
        have hfalse : r.testBit (8 * k + j) = false := by
          rw [hzero]; simp [show ¬(8 * k + j < 8) by omega, show ¬(8 * k + j < 16) by omega,
            show ¬(8 * k + j < 24) by omega, hk32]
        rw [← hbits j hj, hfalse]; simp [hj, hk32]
    · have hu_lt : u.toNat < 2 ^ j :=
        Nat.lt_of_lt_of_le u.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ j))
      simp [hj, Nat.testBit_lt_two_pow hu_lt]
  unfold Mem.encodeInt
  simp only [IntKind.bytes, IntKind.bits, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.cons.injEq, MemByte.byte.injEq, and_true]
  refine ⟨hbyte 0 b0 (fun j hj => by rw [hr_bit]; simp [hj]),
          hbyte 1 b1 (fun j hj => by rw [hr_bit]; simp [show ¬(8 + j < 8) by omega, show 8 + j < 16 by omega]),
          hbyte 2 b2 (fun j hj => by rw [hr_bit]; simp [show ¬(16 + j < 8) by omega, show ¬(16 + j < 16) by omega, show 16 + j < 24 by omega]),
          hbyte 3 b3 (fun j hj => by rw [hr_bit]; simp [show ¬(24 + j < 8) by omega, show ¬(24 + j < 16) by omega, show ¬(24 + j < 24) by omega, show 24 + j < 32 by omega])⟩

private theorem readBytes_subrange {m : Mem} {b : BlockId} {off : Int64} {n foff k : Nat}
    {raw : List MemByte} {bs : List UInt8}
    (hrd : m.readBytes b off n = some raw)
    (hcc : Libc.allConcreteBytes raw = some bs)
    (hsub : foff + k ≤ n) :
    ∃ sub : List UInt8, sub.length = k ∧
      m.readBytes b (Int64.ofInt (off.toInt + foff)) k = some (sub.map MemByte.byte) := by
  obtain ⟨hbslen, _, blk, hb, hlo, hhi, hbytes⟩ := readBytes_allConcrete_to_bytes hrd hcc
  have hpd : ptrDiffLimit = 2 ^ 63 := rfl
  have hszlt : blk.size < 2 ^ 63 := by rw [← hpd]; exact blk.sizeLt
  have hoff_eq : (Int64.ofInt (off.toInt + foff)).toInt = off.toInt + foff := by
    change (BitVec.ofInt 64 (off.toInt + foff)).toInt = off.toInt + foff
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    have h1 : (off.toInt + foff) % (2 ^ 64 : Nat) = off.toInt + foff :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; split <;> omega
  let sub : List UInt8 := List.ofFn fun (i : Fin k) => bs[foff + i.val]'(by omega)
  have hsub_len : sub.length = k := by simp [sub]
  refine ⟨sub, hsub_len, ?_⟩
  unfold Mem.readBytes
  rw [hb]
  have hin : Mem.inBounds blk (Int64.ofInt (off.toInt + foff)) k = true := by
    unfold Mem.inBounds
    have h1 : 0 ≤ (Int64.ofInt (off.toInt + foff)).toInt := by omega
    have h2 : (Int64.ofInt (off.toInt + foff)).toInt.toNat + k ≤ blk.size := by omega
    simp only [h1, h2, decide_true, Bool.and_self]
  simp only [hin, guard, pure, Pure.pure, bind, Option.bind, ↓reduceIte, Option.some.injEq]
  apply List.ext_getElem (by simp [sub])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  have hi_k : i < k := by simpa using hi1
  have hsub_i : sub[i]'(by rw [hsub_len]; exact hi_k) = bs[foff + i]'(by omega) := by
    simp [sub]
  rw [hsub_i]
  have hidx : (Int64.ofInt (off.toInt + foff)).toInt.toNat + i = off.toInt.toNat + (foff + i) := by omega
  rw [hidx]
  exact hbytes (foff + i) (by omega)

private theorem readVal_i64_of_readStat {tags : TypeEnv} {m : Mem} {st : Val} {foff : Nat}
    (hstat : ReadStat m st) (hfoff : foff + 8 ≤ 144) (hmod : foff % 8 = 0) :
    ∃ b off blk bv, st = .ptr b off ∧ m.blocks b = some blk ∧
      0 ≤ off.toInt ∧ off.toInt + 144 ≤ blk.size ∧
      Int64.ofInt (off.toInt + foff) = off + Int64.ofInt (foff : Int) ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) (.int .i64) = some (.int .i64 bv) ∧
      Sem.readVal {} m b (off + Int64.ofInt (foff : Int)) (.int .i64) = some (.int .i64 bv) := by
  obtain ⟨⟨b, off, raw, bs, rfl, hrd, hcc⟩, ⟨b', off', blk', hpeq, hb', hal'⟩⟩ := hstat
  injection hpeq with h1 h2; subst h1 h2
  obtain ⟨_, _, blk, hb, hlo, hhi, _⟩ := readBytes_allConcrete_to_bytes hrd hcc
  rw [hb] at hb'; injection hb' with hb'; subst hb'
  have hpd : ptrDiffLimit = 2 ^ 63 := rfl
  have hszlt : blk.size < 2 ^ 63 := by rw [← hpd]; exact blk.sizeLt
  obtain ⟨sub, hsub_len, hsub_rd⟩ := readBytes_subrange hrd hcc hfoff
  obtain ⟨bv, hdec⟩ := decodeInt_of_bytes (k := .i64) hsub_len
  have hoff_add : Int64.ofInt (off.toInt + foff) = off + Int64.ofInt (foff : Int) := by
    rcases off with ⟨⟨obv⟩⟩
    change Int64.ofUInt64 ⟨BitVec.ofInt 64 (obv.toInt + foff)⟩ =
      Int64.ofUInt64 ⟨obv + BitVec.ofInt 64 foff⟩
    congr 2
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
  have hoff_toInt : (Int64.ofInt (off.toInt + foff)).toInt = off.toInt + foff := by
    change (BitVec.ofInt 64 (off.toInt + foff)).toInt = off.toInt + foff
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    have h1 : (off.toInt + foff) % (2 ^ 64 : Nat) = off.toInt + foff :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; split <;> omega
  have hal_sub : Mem.isAligned blk (Int64.ofInt (off.toInt + foff)) 8 = true := by
    unfold Mem.isAligned at hal' ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal' ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have h1 : (Int64.ofInt (off.toInt + foff)).toInt.toNat = off.toInt.toNat + foff := by omega
    rw [h1]
    have hdiv := hal'.2
    omega
  have hrdVal : ∀ t : TypeEnv,
      Sem.readVal t m b (Int64.ofInt (off.toInt + foff)) (.int .i64) = some (.int .i64 bv) := by
    intro t
    unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, hb, IntKind.align, IntKind.bytes, IntKind.bits, hal_sub,
      hsub_rd, hdec, guard_true, pure, Pure.pure, bind, Option.bind]
  refine ⟨b, off, blk, bv, rfl, hb, hlo, hhi, hoff_add, hrdVal tags, ?_⟩
  rw [← hoff_add]; exact hrdVal {}

/-! ## 2. `get_stat_birthtime_ns` & `stat_time_normalize` -/

private def birthtimeSpec : PCMFnSpec where
  paramTys := [.ptr (.const_ (.structTy "stat"))]
  retTy := .int .i64
  ghost := Val
  pre := fun st args => ⌜args = [st]⌝
  post := fun _ _ rv => ⌜rv = .int .i64 0⌝

private theorem get_stat_birthtime_ns_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "get_stat_birthtime_ns"
      Gl.StatTime.sourceTU_fn_get_stat_birthtime_ns birthtimeSpec := by
  pcm_enter
  have ⟨heq, _hSt'⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt; injection heq with h1; cases h1
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.return_val_pcm rfl rfl rfl rfl (PCMSt.free_stackSlot _hSt') fun hfr =>
    hk _ _ _ (PCMSt.intro_pure_only rfl hfr) trivial

private def normalizeSpec : PCMFnSpec where
  paramTys := [.int .i32, .ptr (.structTy "stat")]
  retTy := .int .i32
  ghost := BitVec 32 × Val
  pre := fun g args => ⌜args = [.int .i32 g.1, g.2]⌝
  post := fun g _ rv => ⌜rv = .int .i32 g.1⌝

private theorem stat_time_normalize_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "stat_time_normalize"
      Gl.StatTime.sourceTU_fn_stat_time_normalize normalizeSpec := by
  pcm_enter
  have ⟨heq, _hSt'⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt; injection heq with h1 h2; injection h2 with h2; cases h1; cases h2
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.read_var_stackSlot rfl rfl rfl (by rfl) _hSt' ?_
  intro _
  refine WP.return_val_pcm rfl rfl (castVal_int_self (k := .i32) (ty := .int .i32) rfl rfl) rfl
    (by pcm_free_stack) fun hfr =>
    hk _ _ _ (PCMSt.intro_pure_only rfl hfr) trivial

/-! ## 3. `get_stat_atime_ns`, `get_stat_mtime_ns`, `get_stat_ctime_ns` -/

private def statNsSpec (tags : TypeEnv) (foff : Nat) : PCMFnSpec where
  paramTys := [.ptr (.const_ (.structTy "stat"))]
  retTy := .int .i64
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + foff < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + foff + 8) Frac.half (.int .i64) (.int .i64 g.2.2)
  post := fun g _ rv =>
    ⌜rv = .int .i64 g.2.2⌝ ∗
    PointsTo tags g.1 (g.2.1 + foff + 8) Frac.half (.int .i64) (.int .i64 g.2.2)

private def mkStatNsFn (link : Linkage) (nm fld : String) : FnDef :=
  { linkage := link, retTy := .int .i64, name := nm,
    params := [⟨"st", .ptr (.const_ (.structTy "stat"))⟩], variadic := false,
    body := .block [.returnStmt (some (.member (.paren (.arrow (.paren (.var "st")) fld)) "tv_nsec"))] }

private theorem stat_ns_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {link : Linkage} {nm fld : String} {foff : Nat}
    (hfl1 : fieldLayout? prog.tags (.const_ (.structTy "stat")) fld =
      some (foff, .structTy "timespec"))
    (hfl2 : fieldLayout? prog.tags (.structTy "timespec") "tv_nsec" =
      some (8, .typedef "__syscall_slong_t" (.int .i64))) :
    PCMBodyValid prog cfg ext n nm (mkStatNsFn link nm fld) (statNsSpec prog.tags foff) := by
  pcm_enter
  have ⟨⟨heq, hlim⟩, _hSt'⟩ :=
    ((_hSt.conseq (psep_comm _ _).mp).conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear _hSt; injection heq with h1; cases h1
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have hslot : PCMSt _m
      (StackSlot prog.tags _b (.ptr (.const_ (.structTy "stat")))
        (.ptr _g.1 (Int64.ofInt (_g.2.1 : Int))) ∗
       PointsTo prog.tags _g.1 (_g.2.1 + foff + 8) Frac.half (.int .i64) (.int .i64 _g.2.2)) _F :=
    _hSt'.conseq (by pcm_cancel)
  refine WP.read_var_stackSlot (by simp) rfl rfl (by rfl) hslot ?_
  intro _
  refine wp_arrow_lval hfl1 (by omega) ?_
  refine wp_member_read_pointsTo (pty := .int .i64) hfl2 hlim rfl rfl rfl
    (hslot.conseq (psep_comm _ _).mp) ?_
  intro _
  refine WP.return_val_pcm rfl rfl (castVal_int_self (k := .i64) (ty := .int .i64) rfl rfl) rfl
    (PCMSt.free_stackSlot hslot) fun hfr =>
    hk _ _ _ (hfr.conseq (psep_pure_intro_left rfl (Entails.refl _))) trivial

private theorem run_stat_ns {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {link : Linkage} {fn : FnDef} {nm fld : String} {foff : Nat} {st : Val}
    (hfn : prog.fns nm = some fn)
    (hp : prog.fnProtos nm = some (.int .i64, [.ptr (.const_ (.structTy "stat"))], false))
    (hdef : fn = mkStatNsFn link nm fld)
    (hfl1 : fieldLayout? prog.tags (.const_ (.structTy "stat")) fld =
      some (foff, .structTy "timespec"))
    (hfl2 : fieldLayout? prog.tags (.structTy "timespec") "tv_nsec" =
      some (8, .typedef "__syscall_slong_t" (.int .i64)))
    (hfoff_le : (foff + 8) + 8 ≤ 144) (hfoff_mod : (foff + 8) % 8 = 0)
    (hstat : ReadStat m st) :
    ∃ s, callState prog env m os nm [st] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.int .i64) rv ∧
        (∃ rv_bv : BitVec 64, rv = .int .i64 rv_bv ∧
          ReadI64At m st (Int64.ofInt ((foff + 8 : Nat) : Int)) (Int64.ofBitVec rv_bv)) ∧
        FramePreserved m m' (fun _ => False) := by
  obtain ⟨b, off, blk, bv, rfl, hb, hlo, hhi, hadd, hrd_prog, hrd_empty⟩ :=
    readVal_i64_of_readStat (tags := prog.tags) hstat hfoff_le hfoff_mod
  have hpd : ptrDiffLimit = 2 ^ 63 := rfl
  have hszlt : blk.size < 2 ^ 63 := by rw [← hpd]; exact blk.sizeLt
  have hoff_nat : Int64.ofInt (off.toInt.toNat : Int) = off := int64_ofInt_toInt_toNat hlo
  have hlim : off.toInt.toNat + foff < ptrDiffLimit := by rw [hpd]; omega
  have hoff_sum : (Int64.ofInt (off.toInt + (foff + 8 : Nat))).toInt.toNat =
      off.toInt.toNat + foff + 8 := by
    have heq : (Int64.ofInt (off.toInt + (foff + 8 : Nat))).toInt = off.toInt + (foff + 8 : Nat) := by
      change (BitVec.ofInt 64 (off.toInt + (foff + 8 : Nat))).toInt = _
      rw [BitVec.toInt_ofInt, Int.bmod_def]
      have h1 : (off.toInt + (foff + 8 : Nat)) % (2 ^ 64 : Nat) = off.toInt + (foff + 8 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1]; split <;> omega
    omega
  obtain ⟨_, _, _, _, _, hpt⟩ := of_frameHalf_readVal (tags := prog.tags) (allowed := fun _ => False)
    (ty := .int .i64) rfl hrd_prog
  rw [hoff_sum] at hpt
  have hparams_ty : fn.params.map (·.ty) = [.ptr (.const_ (.structTy "stat"))] := by rw [hdef]; rfl
  have hbody_ok : stmtOk (fun _ => false) fn.body = true := by rw [hdef]; rfl
  refine stateless_of_pcm_frameHalf
    (Q := fun _ => PointsTo prog.tags b (off.toInt.toNat + foff + 8) Frac.half (.int .i64) (.int .i64 bv))
    hfn (by rw [hparams_ty]; exact hp) hbody_ok ?_
  intro n s hs
  have hvalid : PCMFnValid prog strict emptyExt n nm (statNsSpec prog.tags foff) :=
    PCMBodyValid.to_fnValid hfn ⟨hparams_ty, by rw [hdef]; rfl, by rw [hdef]; rfl⟩
      (fun _ => by rw [hdef]; exact stat_ns_body hfl1 hfl2) n
  have hd := callState_stepDet (cfg := strict) hp hs
  have hco := coerceCallArgs_one (castVal_ptr_self (m := m) (el := .const_ (.structTy "stat")) (Or.inr ⟨b, off, rfl⟩))
  have hs0 : PCMSt m ((statNsSpec prog.tags foff).pre (b, off.toInt.toNat, bv) [.ptr b off])
      (frameHalfPCM m (fun _ => False)) := by
    dsimp only [statNsSpec]
    exact hpt.conseq (psep_pure_intro_left ⟨by rw [hoff_nat], hlim⟩ (Entails.refl _))
  refine wp_of_callState hd hvalid rfl hco hs0 trivial rfl ?_
  intro rv m' os' hpost _
  dsimp only [statNsSpec] at hpost
  obtain ⟨rfl, hpt'⟩ := hpost.elim_pure_left
  exact ⟨.int .i64 bv, castVal_int_self (k := .i64) (ty := .int .i64) rfl rfl, hpt', ⟨bv, rfl⟩,
    bv, rfl, b, off, rfl, hrd_empty⟩

/-! ## 4. `fseterr` -/

private def fseterrSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.typedef "FILE" (.structTy "_IO_FILE"))]
  retTy := .void
  ghost := BlockId × Nat × BitVec 32 × BlockMeta
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.perm = .rw⌝ ∗
    BlockInfo g.1 g.2.2.2 ∗
    PointsTo tags g.1 g.2.1 Frac.full (.int .i32) (.int .i32 g.2.2.1)
  post := fun g _ _ =>
    BlockInfo g.1 g.2.2.2 ∗
    PointsTo tags g.1 g.2.1 Frac.full (.int .i32) (.int .i32 (g.2.2.1 ||| 32#32))

private theorem applyBinary_or32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} (old : BitVec 32) :
    applyBinary cfg tags m .bitOr (.int .i32 old) (.int .i32) (ofIntCast .i32 32) (.int .i32) =
      some (.int .i32 (old ||| 32#32), .int .i32) := by
  have h1 : BitVec.ofInt 32 old.toInt = old := BitVec.ofInt_toInt
  unfold applyBinary evalIntBinary ofIntCast
  simp [CTy.isPtr, CTy.unqual, valAsInt?, IntKind.signed, IntKind.bits, IntKind.usualArith, h1]
  rfl

private theorem fseterr_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl : fieldLayout? prog.tags (.typedef "FILE" (.structTy "_IO_FILE")) "_flags" =
      some (0, .int .i32)) :
    PCMBodyValid prog cfg ext n "fseterr"
      Gl.Fseterr.sourceTU_fn_fseterr (fseterrSpec prog.tags) := by
  pcm_enter
  have ⟨⟨heq, hlim, hrw⟩, _hSt'⟩ :=
    ((_hSt.conseq (psep_comm _ _).mp).conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear _hSt; injection heq with h1; cases h1
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have hslot : PCMSt _m
      (StackSlot prog.tags _b (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))
        (.ptr _g.1 (Int64.ofInt (_g.2.1 : Int))) ∗
       (BlockInfo _g.1 _g.2.2.2 ∗
        PointsTo prog.tags _g.1 _g.2.1 Frac.full (.int .i32) (.int .i32 _g.2.2.1))) _F :=
    _hSt'.conseq (by pcm_cancel)
  refine WP.read_var_stackSlot (by simp) rfl rfl (by rfl) hslot ?_
  intro _
  refine wp_arrow_lval hfl hlim ?_
  simp only [Nat.add_zero]
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have hpt0 : PCMSt _m
      (BlockInfo _g.1 _g.2.2.2 ∗
       PointsTo prog.tags _g.1 _g.2.1 Frac.full (.int .i32) (.int .i32 _g.2.2.1) ∗
       StackSlot prog.tags _b (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))
        (.ptr _g.1 (Int64.ofInt (_g.2.1 : Int)))) _F :=
    hslot.conseq (by pcm_cancel)
  have hpt_rd : PCMSt _m
      (PointsTo prog.tags _g.1 _g.2.1 Frac.full (.int .i32) (.int .i32 _g.2.2.1) ∗
       (BlockInfo _g.1 _g.2.2.2 ∗
        StackSlot prog.tags _b (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))
          (.ptr _g.1 (Int64.ofInt (_g.2.1 : Int))))) _F :=
    hpt0.conseq (by pcm_cancel)
  have hrd : Sem.readVal prog.tags _m _g.1 (Int64.ofInt (_g.2.1 : Int)) (.int .i32) =
      some (.int .i32 _g.2.2.1) :=
    PCMSt.readVal hpt_rd
  have hor := applyBinary_or32_i32 (cfg := cfg) (tags := prog.tags) (m := _m) _g.2.2.1
  have hcast : castVal _m (.int .i32) (.int .i32 (_g.2.2.1 ||| 32#32)) =
      some (.int .i32 (_g.2.2.1 ||| 32#32)) :=
    castVal_int_self (k := .i32) (ty := .int .i32) rfl rfl
  obtain ⟨m2, hwr, hSt2⟩ :=
    PCMSt.writeVal hpt0 hrw rfl (v' := .int .i32 (_g.2.2.1 ||| 32#32)) rfl
  refine WP.of_exprPure
    (es' := .ret (.rval (.int .i32 (_g.2.2.1 ||| 32#32)) (.int .i32)) [])
    (mods' := [⟨_g.1, Int64.ofInt (_g.2.1 : Int), sizeofTy prog.tags (.int .i32)⟩])
    (m' := m2) ?_ ?_
  · unfold stepExprPure assignOpToBin? writePlace
    simp only [CTy.unqual, hrd, hor, hcast, hwr, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, pure, Pure.pure, bind, Option.bind]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil]
  have hSt2' : PCMSt m2
      (StackSlot prog.tags _b (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))
        (.ptr _g.1 (Int64.ofInt (_g.2.1 : Int))) ∗
       (BlockInfo _g.1 _g.2.2.2 ∗
        PointsTo prog.tags _g.1 _g.2.1 Frac.full (.int .i32) (.int .i32 (_g.2.2.1 ||| 32#32)))) _F :=
    hSt2.conseq (by pcm_cancel)
  have hfree : PCMSt (m2.freeStack [_b])
      (BlockInfo _g.1 _g.2.2.2 ∗
       PointsTo prog.tags _g.1 _g.2.1 Frac.full (.int .i32) (.int .i32 (_g.2.2.1 ||| 32#32))) _F :=
    PCMSt.free_stackSlot hSt2'
  refine WP.of_det rfl ?_
  exact hk _ _ _ hfree trivial

/-! ## 5. Dispatchers for `gl/stat-time.c` & `gl/fseterr.c` -/

theorem stat_time_contracts {gb sb str eb prog env m0 os0}
    (init : initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c : FnContract Unit} (hc : c ∈ Gl.StatTime.sourceTUContracts)
    (m : Mem) (os : OSState) (args : List Val)
    (len : args.length = c.paramTys.length)
    (typed : ∀ p ∈ c.paramTys.zip args, ValHasCTy p.1 p.2)
    (pre : c.pre prog.tags (fun _ => False) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b) := by
  have link := initProg_progOfTUs init
  change c ∈ [Gl.StatTime.get_stat_atime_ns_contract, Gl.StatTime.get_stat_ctime_ns_contract,
    Gl.StatTime.get_stat_mtime_ns_contract, Gl.StatTime.get_stat_birthtime_ns_contract,
    Gl.StatTime.stat_time_normalize_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · change args.length = 1 at len
    obtain ⟨st, rfl⟩ : ∃ v, args = [v] := by
      cases args with | nil => simp at len | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at len
    have hfn : prog.fns "get_stat_atime_ns" = some Gl.StatTime.sourceTU_fn_get_stat_atime_ns := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "get_stat_atime_ns" = some (.int .i64, [.ptr (.const_ (.structTy "stat"))], false) := by rw [link.2.2.1]; cbv
    have hfl1 : fieldLayout? prog.tags (.const_ (.structTy "stat")) "st_atim" = some (72, .structTy "timespec") := by rw [link.1]; cbv
    have hfl2 : fieldLayout? prog.tags (.structTy "timespec") "tv_nsec" = some (8, .typedef "__syscall_slong_t" (.int .i64)) := by rw [link.1]; cbv
    obtain ⟨s, hs, hsafe, hterm, hpost⟩ := run_stat_ns hfn hp rfl hfl1 hfl2 (by omega) rfl pre
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨ht, ⟨bv, rfl, hrd⟩, hfr⟩ := hpost rv m' os' hstar
    exact ⟨ht, hrd, hfr⟩
  · change args.length = 1 at len
    obtain ⟨st, rfl⟩ : ∃ v, args = [v] := by
      cases args with | nil => simp at len | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at len
    have hfn : prog.fns "get_stat_ctime_ns" = some Gl.StatTime.sourceTU_fn_get_stat_ctime_ns := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "get_stat_ctime_ns" = some (.int .i64, [.ptr (.const_ (.structTy "stat"))], false) := by rw [link.2.2.1]; cbv
    have hfl1 : fieldLayout? prog.tags (.const_ (.structTy "stat")) "st_ctim" = some (104, .structTy "timespec") := by rw [link.1]; cbv
    have hfl2 : fieldLayout? prog.tags (.structTy "timespec") "tv_nsec" = some (8, .typedef "__syscall_slong_t" (.int .i64)) := by rw [link.1]; cbv
    obtain ⟨s, hs, hsafe, hterm, hpost⟩ := run_stat_ns hfn hp rfl hfl1 hfl2 (by omega) rfl pre
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨ht, ⟨bv, rfl, hrd⟩, hfr⟩ := hpost rv m' os' hstar
    exact ⟨ht, hrd, hfr⟩
  · change args.length = 1 at len
    obtain ⟨st, rfl⟩ : ∃ v, args = [v] := by
      cases args with | nil => simp at len | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at len
    have hfn : prog.fns "get_stat_mtime_ns" = some Gl.StatTime.sourceTU_fn_get_stat_mtime_ns := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "get_stat_mtime_ns" = some (.int .i64, [.ptr (.const_ (.structTy "stat"))], false) := by rw [link.2.2.1]; cbv
    have hfl1 : fieldLayout? prog.tags (.const_ (.structTy "stat")) "st_mtim" = some (88, .structTy "timespec") := by rw [link.1]; cbv
    have hfl2 : fieldLayout? prog.tags (.structTy "timespec") "tv_nsec" = some (8, .typedef "__syscall_slong_t" (.int .i64)) := by rw [link.1]; cbv
    obtain ⟨s, hs, hsafe, hterm, hpost⟩ := run_stat_ns hfn hp rfl hfl1 hfl2 (by omega) rfl pre
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨ht, ⟨bv, rfl, hrd⟩, hfr⟩ := hpost rv m' os' hstar
    exact ⟨ht, hrd, hfr⟩
  · change args.length = 1 at len
    obtain ⟨st, rfl⟩ : ∃ v, args = [v] := by
      cases args with | nil => simp at len | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at len
    have hst : st = .null ∨ ∃ b off, st = .ptr b off := typed (.ptr (.const_ (.structTy "stat")), st) (List.Mem.head _)
    have hfn : prog.fns "get_stat_birthtime_ns" = some Gl.StatTime.sourceTU_fn_get_stat_birthtime_ns := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "get_stat_birthtime_ns" = some (.int .i64, [.ptr (.const_ (.structTy "stat"))], false) := by rw [link.2.2.1]; cbv
    refine stateless_of_pcm_frameHalf (Q := fun _ => pemp) hfn hp rfl ?_
    intro n s hs
    have hvalid : PCMFnValid prog strict emptyExt n "get_stat_birthtime_ns" birthtimeSpec :=
      PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩ (fun _ => get_stat_birthtime_ns_body) n
    have hd := callState_stepDet (cfg := strict) hp hs
    have hco := coerceCallArgs_one (castVal_ptr_self (m := m) (el := .const_ (.structTy "stat")) hst)
    have hs0 : PCMSt m (birthtimeSpec.pre st [st]) (frameHalfPCM m (fun _ => False)) :=
      ⟨Heaplet.empty, ⟨rfl, rfl⟩, Heaplet.compat_empty_left _, by
        rw [Heaplet.op_empty_left]; exact validIn_frameHalfPCM m _⟩
    refine wp_of_callState hd hvalid rfl hco hs0 trivial rfl ?_
    intro rv m' os' hpost _
    obtain ⟨_, ⟨rfl, rfl⟩, hholds⟩ := hpost
    exact ⟨.int .i64 0, rfl, ⟨Heaplet.empty, rfl, hholds⟩, ⟨0, rfl⟩, rfl⟩
  · change args.length = 2 at len
    obtain ⟨r, st, rfl⟩ : ∃ v1 v2, args = [v1, v2] := by
      cases args with | nil => simp at len | cons a tl => cases tl with | nil => simp at len | cons b tl2 => cases tl2 with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at len
    obtain ⟨bv, rfl⟩ : ∃ bv : BitVec 32, r = .int .i32 bv := typed (.int .i32, r) (List.Mem.head _)
    have hst : st = .null ∨ ∃ b off, st = .ptr b off := typed (.ptr (.structTy "stat"), st) (List.Mem.tail _ (List.Mem.head _))
    have hfn : prog.fns "stat_time_normalize" = some Gl.StatTime.sourceTU_fn_stat_time_normalize := by rw [link.2.1]; cbv
    have hp : prog.fnProtos "stat_time_normalize" = some (.int .i32, [.int .i32, .ptr (.structTy "stat")], false) := by rw [link.2.2.1]; cbv
    refine stateless_of_pcm_frameHalf (Q := fun _ => pemp) hfn hp rfl ?_
    intro n s hs
    have hvalid : PCMFnValid prog strict emptyExt n "stat_time_normalize" normalizeSpec :=
      PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩ (fun _ => stat_time_normalize_body) n
    have hd := callState_stepDet (cfg := strict) hp hs
    have hco : coerceCallArgs m [.int .i32, .ptr (.structTy "stat")] false
        [(.int .i32 bv, .void), (st, .void)] = some [.int .i32 bv, st] := by
      unfold coerceCallArgs
      have hc1 := castVal_int_self (m := m) (k := .i32) (ty := .int .i32) (bv := bv) rfl rfl
      have hc2 := castVal_ptr_self (m := m) (el := .structTy "stat") hst
      simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        guard_true, pure, Pure.pure, bind, Option.bind, List.zip_cons_cons, List.zip_nil_right,
        List.mapM, List.mapM.loop, hc1, hc2, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
    have hs0 : PCMSt m (normalizeSpec.pre (bv, st) [.int .i32 bv, st])
        (frameHalfPCM m (fun _ => False)) :=
      ⟨Heaplet.empty, ⟨rfl, rfl⟩, Heaplet.compat_empty_left _, by
        rw [Heaplet.op_empty_left]; exact validIn_frameHalfPCM m _⟩
    refine wp_of_callState hd hvalid rfl hco hs0 trivial rfl ?_
    intro rv m' os' hpost _
    obtain ⟨_, ⟨rfl, rfl⟩, hholds⟩ := hpost
    exact ⟨.int .i32 bv, castVal_int_self (k := .i32) (ty := .int .i32) rfl rfl,
      ⟨Heaplet.empty, rfl, hholds⟩, ⟨bv, rfl⟩, rfl⟩

theorem fseterr_contracts {gb sb str eb prog env m0 os0}
    (init : initProg Libidn2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c : FnContract Unit} (hc : c ∈ Gl.Fseterr.sourceTUContracts)
    (m : Mem) (os : OSState) (args : List Val)
    (len : args.length = c.paramTys.length)
    (pre : c.pre prog.tags (fun _ => False) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b) := by
  have link := initProg_progOfTUs init
  change c ∈ [Gl.Fseterr.fseterr_contract] at hc
  rw [List.mem_singleton] at hc; subst hc
  change args.length = 1 at len
  obtain ⟨fp, rfl⟩ : ∃ v, args = [v] := by
    cases args with | nil => simp at len | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at len
  obtain ⟨⟨b, off, rfl, hwr⟩, ⟨b1, off1, raw, bs, hpeq1, hrd, hcc⟩, ⟨b2, off2, blk2, hpeq2, hb2, hal2⟩⟩ := pre
  injection hpeq1 with h1 h2; subst h1 h2
  injection hpeq2 with h1 h2; subst h1 h2
  obtain ⟨blk, raw_w, hb, hperm, hlo, hhi, hlen_w, hrd_w, hs_full⟩ := pcmSt_writeBuf_full hwr
  rw [hb] at hb2; injection hb2 with hb2; subst hb2
  rw [hrd] at hrd_w; injection hrd_w with hrd_w; subst hrd_w
  obtain ⟨hbs_len, hraw_eq, _, _, _, _, _⟩ := readBytes_allConcrete_to_bytes hrd hcc
  subst hraw_eq
  obtain ⟨old0, hdec⟩ := decodeInt_of_bytes (k := .i32) hbs_len
  let old : BitVec 32 := old0
  have hrd_old : Sem.readVal {} m b off (.int .i32) = some (.int .i32 old) := by
    unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, hb, IntKind.align, IntKind.bytes, IntKind.bits, hal2,
      hrd, hdec, guard_true, pure, Pure.pure, bind, Option.bind]; rfl
  have hoff_nat : Int64.ofInt (off.toInt.toNat : Int) = off := int64_ofInt_toInt_toNat hlo
  have hpd : ptrDiffLimit = 2 ^ 63 := rfl
  have hlim : off.toInt.toNat < ptrDiffLimit := by have := blk.sizeLt; omega
  have hal_nat : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy prog.tags (.int .i32) = 0 := by
    have ha4 : alignofTy prog.tags (.int .i32) = 4 :=
      alignofTy_scalar prog.tags (show scalarKind? (.int .i32) = some (.int .i32) from rfl)
    rw [ha4]
    unfold Mem.isAligned at hal2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal2
    exact hal2.2
  have henc_old : encodeTyped? (.int .i32) (.int .i32 old) = some (bs.map MemByte.byte) := by
    unfold encodeTyped? scalarKind? encodeScalar?
    simp only [CTy.unqual, ↓reduceDIte, Option.bind]
    exact congrArg some (encodeInt_i32_of_decodeInt hbs_len hdec)
  have hpt : PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗
      PointsTo prog.tags b off.toInt.toNat Frac.full (.int .i32) (.int .i32 old))
      (frameHalfPCM m (writes [.ptr b off])) := by
    have hdup := add_blockInfo_frameHalf hb hs_full
    refine hdup.conseq (psep_mono (Entails.refl _) ?_)
    unfold PointsTo
    exact pexists_intro (BlockMeta.ofBlock blk) (pexists_intro (bs.map MemByte.byte)
      (psep_pure_intro_left ⟨henc_old, hal_nat, by simp only [BlockMeta.ofBlock, List.length_map, hbs_len]; omega⟩
        (Entails.refl _)))
  have hfn : prog.fns "fseterr" = some Gl.Fseterr.sourceTU_fn_fseterr := by rw [link.2.1]; cbv
  have hp : prog.fnProtos "fseterr" = some (.void, [.ptr (.typedef "FILE" (.structTy "_IO_FILE"))], false) := by rw [link.2.2.1]; cbv
  have hfl : fieldLayout? prog.tags (.typedef "FILE" (.structTy "_IO_FILE")) "_flags" = some (0, .int .i32) := by rw [link.1]; cbv
  have hmod : (fun x => Gl.Fseterr.fseterr_contract.modSet prog.tags (fun _ => False) () m [.ptr b off] x) =
      writes [.ptr b off] := rfl
  rw [hmod]
  refine stateless_of_pcm_frameHalf
    (Q := fun _ => BlockInfo b (BlockMeta.ofBlock blk) ∗
      PointsTo prog.tags b off.toInt.toNat Frac.full (.int .i32) (.int .i32 (old ||| 32#32)))
    hfn hp rfl ?_
  intro n s hs
  have hvalid : PCMFnValid prog strict emptyExt n "fseterr" (fseterrSpec prog.tags) :=
    PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩ (fun _ => fseterr_body hfl) n
  have hd := callState_stepDet (cfg := strict) hp hs
  have hco := coerceCallArgs_one
    (castVal_ptr_self (m := m) (el := .typedef "FILE" (.structTy "_IO_FILE")) (Or.inr ⟨b, off, rfl⟩))
  have hs0 : PCMSt m ((fseterrSpec prog.tags).pre (b, off.toInt.toNat, old, BlockMeta.ofBlock blk) [.ptr b off])
      (frameHalfPCM m (writes [.ptr b off])) := by
    dsimp only [fseterrSpec]
    exact hpt.conseq (psep_pure_intro_left ⟨by rw [hoff_nat], hlim, hperm⟩ (Entails.refl _))
  refine wp_of_callState_void hd hvalid rfl hco hs0 trivial rfl ?_
  intro rv m' os' hpost _
  dsimp only [fseterrSpec] at hpost
  have hrd_new_prog : Sem.readVal prog.tags m' b off (.int .i32) = some (.int .i32 (old ||| 32#32)) := by
    rw [← hoff_nat]
    exact PCMSt.readVal (hpost.conseq (psep_comm _ _).mp)
  have hrd_new : Sem.readVal {} m' b off (.int .i32) = some (.int .i32 (old ||| 32#32)) := by
    unfold Sem.readVal at hrd_new_prog ⊢; exact hrd_new_prog
  exact ⟨hpost, rfl, b, off, old, rfl, hrd_old, hrd_new⟩

end Libidn2.Proof.StatFseterr
