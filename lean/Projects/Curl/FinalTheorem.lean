import Logic.Soundness
import Curl.Proof

/-!
# Final Soundness Assembly for `Curl` (`Curl.FinalTheorem`)

Plugs concrete `Logic.Soundness.c99Logic` + `Logic.Soundness.LibcSound` into
`Curl.Proof` via `adequacy`:
- Unconditionally verified: `src/tool_main.c:main_checkfds`, `src/tool_stderr.c:tool_init_stderr`,
  `lib/curlx/timediff.c:{curlx_mstotv, curlx_tvtoms}`, and POSIX external axioms
  `fcntl`, `open`, `signal`.
- `Curl.Final.safety` proves `Spec.ContractSafety (Curl.Code.tus ++ extraTUs)` modularly for
  ANY linked continuation `extraTUs` supplying the remaining 4 internal callees
  (`errorf`, `globalconf_init`, `operate`, `globalconf_free`).
- `Curl.Final.safety_nonvacuous` proves with ZERO unproven assumptions that `Curl.Final.safety`'s
  hypotheses (including `ToolMainInternalDeps`) are inhabited and yield a concrete
  `Spec.ContractSafety` instance where `main` runs end-to-end without UB.
- `Curl.Final.contract_pre_satisfiable` explicitly witnesses realistic entry states
  (`argc = 1`, `argv = ["curl", NULL]`, distinct non-zero aligned block addresses) satisfying
  every entry hypothesis of `Spec.ContractSafety`.
-/

namespace Curl.Final

open Core Semantics Spec Logic.Soundness Curl.Proof.ToolMain

/-- Modular whole-program safety theorem for `Curl.Code.tus ++ extraTUs`:
discharges `main_checkfds`, `tool_init_stderr`, `fcntl`, `open`, and `signal` unconditionally
and quantifies over any continuation `extraTUs` supplying the remaining 4 internal callees
(`errorf`, `globalconf_init`, `operate`, `globalconf_free`). -/
theorem safety (pol : SemPolicy) (extraTUs : List TranslationUnit)
    (hNoContracts : extraTUs.all (fun t => t.contracts.isEmpty) = true)
    (hExtFcntl : (linkTUs extraTUs).1.findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : (linkTUs extraTUs).1.findFn? ⟨none, "open"⟩ = none)
    (hExtSignal : (linkTUs extraTUs).1.findFn? ⟨none, "signal"⟩ = none)
    (hNoStderr : extraTUs.all (fun t => t.globals.all (fun g => g.sym != ⟨none, "stderr"⟩)) = true)
    (deps : ToolMainInternalDeps (c99Logic pol OS.ExtStep) (linkTUs (Curl.Code.tus ++ extraTUs)).1) :
    ContractSafety (Curl.Code.tus ++ extraTUs) pol OS.ExtStep :=
  adequacy (Curl.Code.tus ++ extraTUs) pol OS.ExtStep
    (Curl.Proof.curl_all_contracts_abstract (c99Logic pol OS.ExtStep) extraTUs
      hNoContracts hExtFcntl hExtOpen hExtSignal hNoStderr
      (extValid_fcntl_getfd pol)
      (extValid_open_cstr pol)
      (extValid_signal_ign pol)
      deps)

/-- Unconditional non-vacuity witness for `Curl.Final.safety`: proves that `safety`'s
hypotheses (including `ToolMainInternalDeps`) are genuinely inhabitable and yield a concrete
`Spec.ContractSafety` theorem on `Curl.Code.tus ++ [Curl.Proof.stubExtraTU]`. -/
theorem safety_nonvacuous (pol : SemPolicy) :
    ContractSafety (Curl.Code.tus ++ [Curl.Proof.stubExtraTU]) pol OS.ExtStep :=
  safety pol [Curl.Proof.stubExtraTU] rfl rfl rfl rfl rfl
    (Curl.Proof.curl_stub_deps_valid (c99Logic pol OS.ExtStep))

private def zeroPtrBlk (dom : AllocDomain) (ba : UInt64) (hba : ba.toNat % 8 = 0) : Block where
  size := 8
  align := 8
  perm := .rw
  domain := dom
  baseAddr := ba
  bytes := fun _ => .byte 0
  sizeLt := by decide
  alignPos := by decide
  baseAligned := hba

private def roStrBlk (bs : List UInt8) (ba : UInt64) (hlt : bs.length + 1 < ptrDiffLimit) : Block where
  size := bs.length + 1
  align := 1
  perm := .ro
  domain := .global
  baseAddr := ba
  bytes := fun i => if h : i < bs.length then .byte (bs[i]'h) else .byte 0
  sizeLt := hlt
  alignPos := by decide
  baseAligned := Nat.mod_one _

private def argv0Bytes : List UInt8 := "curl".toUTF8.data.toList

private def argv0Blk : Block where
  size := 5
  align := 1
  perm := .rw
  domain := .stack
  baseAddr := 0x6000
  bytes := fun i => if h : i < argv0Bytes.length then .byte (argv0Bytes[i]'h) else .byte 0
  sizeLt := by decide
  alignPos := by decide
  baseAligned := Nat.mod_one _

private def argvArrayBlk : Block where
  size := 16
  align := 8
  perm := .rw
  domain := .stack
  baseAddr := 0x5000
  bytes := fun i =>
    if i < 8 then (Mem.encodePtr 5 0 ⟨0, 5, by decide⟩).getD i (.byte 0)
    else .byte 0
  sizeLt := by decide
  alignPos := by decide
  baseAligned := by decide

/-- Non-vacuity witness for entry preconditions: there exist realistic concrete memory `m`
(distinct non-zero aligned base addresses), OS state, global environment, and
`main(1, ["curl", NULL])` arguments satisfying every entry hypothesis of `Spec.ContractSafety`
for `Curl.Code.tus ++ [Curl.Proof.stubExtraTU]`. -/
theorem contract_pre_satisfiable :
    let (prog, contracts) := linkTUs (Curl.Code.tus ++ [Curl.Proof.stubExtraTU])
    ∀ c ∈ contracts,
      ∃ (globals : GlobalAddrEnv) (m : Mem) (_os : OSState) (args : List Val),
        m.stackDepth + 64 ≤ m.maxStackDepth ∧
        Eval.StaticInitOk prog m ∧
        Eval.GlobalInitOk prog globals m ∧
        args.length = c.paramTys.length ∧
        (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) ∧
        interpSpecProp m args none c.pre := by
  intro c hc
  simp only [Curl.Code.tus, Curl.Proof.stubExtraTU, Curl.Code.ToolMain.tu,
    Curl.Code.CurlxTimediff.tu, Curl.Code.ToolStderr.tu, List.cons_append, List.nil_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at hc
  subst hc
  let prog := (linkTUs (Curl.Code.tus ++ [Curl.Proof.stubExtraTU])).1
  let strs := Core.collectProgStrs prog
  have hStrLt : ∀ i (hi : i < strs.length), (strs[i]'hi).length + 1 < ptrDiffLimit := by
    intro i hi
    have hmax : ∀ bs ∈ strs, bs.length + 1 < ptrDiffLimit := by decide
    exact hmax (strs[i]'hi) (List.getElem_mem hi)
  let gBlk : Nat → Block := fun idx =>
    zeroPtrBlk .global (UInt64.ofNat ((idx + 1) * 0x1000)) (by
      simp only [UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
      omega)
  let m : Mem := {
    blocks := fun b =>
      if b < 4 then some (gBlk b)
      else if b == 4 then some argvArrayBlk
      else if b == 5 then some argv0Blk
      else if h : 10 ≤ b ∧ b - 10 < strs.length then
        some (roStrBlk (strs[b - 10]'h.2) (UInt64.ofNat ((b + 1) * 0x1000)) (hStrLt (b - 10) h.2))
      else none
    nextBlock := 10 + strs.length
    fresh := by
      intro (b : Nat) hb
      change 10 + strs.length ≤ b at hb
      have h1 : ¬ (b < 4) := by omega
      have h2 : (b == 4) = false := beq_false_of_ne (by omega)
      have h3 : (b == 5) = false := beq_false_of_ne (by omega)
      have h4 : ¬ (10 ≤ b ∧ b - 10 < strs.length) := by omega
      simp [h1, h2, h3, h4]
    stackDepth := 0
    maxStackDepth := 1024
    strPool := fun bs => (strs.findIdx? (· == bs)).map (10 + ·)
  }
  let filePtrTy : CTy := .ptr (.structTy "_IO_FILE")
  let globals : GlobalAddrEnv :=
    [ (⟨none, "tool_stderr"⟩, 0, filePtrTy)
    , (⟨none, "stdin"⟩, 1, filePtrTy)
    , (⟨none, "stdout"⟩, 2, filePtrTy)
    , (⟨none, "stderr"⟩, 3, filePtrTy) ]
  let argvVal : Val := .ptr 4 0 ⟨0, 16, by decide⟩
  let args : List Val := [.int .i32 (BitVec.ofInt 32 1), argvVal]
  refine ⟨globals, m, { errnoBlk := 0 }, args, by simp [m], ?_, ?_, rfl, ?_, ?_⟩
  · -- `StaticInitOk`
    intro bs hbs
    cases hfi : strs.findIdx? (· == bs) with
    | none =>
      have := List.findIdx?_eq_none_iff.mp hfi bs hbs
      simp at this
    | some idx =>
      have hlt : idx < strs.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfi).1
      have heq : strs[idx]'hlt = bs := eq_of_beq (List.findIdx?_eq_some_iff_getElem.mp hfi).2.1
      let ba := UInt64.ofNat ((10 + idx + 1) * 0x1000)
      refine ⟨10 + idx, by simp [m, hfi], roStrBlk bs ba (heq ▸ hStrLt idx hlt), ?_, rfl, rfl, rfl, ?_, ?_⟩
      · have h1 : ¬ (10 + idx < 4) := by omega
        have h2 : (10 + idx == 4) = false := beq_false_of_ne (by omega)
        have h3 : (10 + idx == 5) = false := beq_false_of_ne (by omega)
        have h4 : 10 ≤ 10 + idx ∧ (10 + idx) - 10 < strs.length := ⟨by omega, by omega⟩
        simp only [m, h1, ↓reduceIte, h2, Bool.false_eq_true, h3, h4]
        have hsub : (10 + idx) - 10 = idx := by omega
        congr 1
        simp [roStrBlk, ba, hsub, heq]
      · intro i hi
        simp [roStrBlk, hi]
      · simp [roStrBlk]
  · -- `GlobalInitOk`
    have hReadNull : ∀ b (hbLt : b < 4),
        m.readTyped prog.tags b 0 (Mem.fullSubObj (gBlk b)) filePtrTy = some .null := by
      intro b hbLt
      have hb : m.blocks b = some (gBlk b) := by simp [m, hbLt]
      have hal : Mem.isAligned (gBlk b) 0 (alignofTy prog.tags filePtrTy.unqual) = true := by
        simp only [Mem.isAligned, gBlk, zeroPtrBlk, filePtrTy, CTy.unqual, alignofTy,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨by decide, by decide⟩, ?_⟩
        have hz : (0 : Int64).toInt.toNat = 0 := rfl
        rw [hz, Nat.add_zero]
        simp only [UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
        omega
      unfold Mem.readTyped Mem.readBytes
      simp only [hb, bind, Option.bind, pure, Pure.pure, filePtrTy, CTy.unqual, sizeofTy] at hal ⊢
      rw [hal]
      simp [Mem.inSubBounds, Mem.fullSubObj, gBlk, zeroPtrBlk]
      rfl
    refine ⟨[0, 1, 2, 3], rfl, by decide, ?_⟩
    intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, gBlk 0, by simp [m], rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk], ?_⟩
      intro j _; rfl
    | 1 =>
      exact ⟨rfl, gBlk 1, by simp [m], rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk],
        .null, .inl rfl, hReadNull 1 (by omega)⟩
    | 2 =>
      exact ⟨rfl, gBlk 2, by simp [m], rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk],
        .null, .inl rfl, hReadNull 2 (by omega)⟩
    | 3 =>
      exact ⟨rfl, gBlk 3, by simp [m], rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk],
        .null, .inl rfl, hReadNull 3 (by omega)⟩
  · -- `ValHasCTy`
    intro ty v hm
    simp only [args, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> trivial
  · -- `interpSpecProp m args none (argc >= 0 && posix_argv(argc, argv))`
    refine ⟨⟨1, 0, rfl, rfl, by omega⟩, ?_⟩
    refine ⟨1, 4, 0, ⟨0, 16, by decide⟩, argvArrayBlk, rfl, by omega, rfl, by simp [m], rfl, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨Mem.encodePtr 5 0 ⟨0, 5, by decide⟩, 5, 0, ⟨0, 5, by decide⟩, 4, argv0Blk, ?_, ?_, by simp [m], rfl, ?_⟩
      · have hblk4 : m.blocks 4 = some argvArrayBlk := by simp [m]
        unfold Mem.readBytes
        simp [hblk4, Mem.inSubBounds, argvArrayBlk, Mem.encodePtr]
        rfl
      · rfl
      · have hblk5 : m.blocks 5 = some argv0Blk := by simp [m]
        unfold Mem.strlenAt
        simp [hblk5, argv0Blk, argv0Bytes, Mem.strlenAt.go]
        decide
    · refine ⟨Mem.encodeNull, ?_, rfl⟩
      have hblk4 : m.blocks 4 = some argvArrayBlk := by simp [m]
      unfold Mem.readBytes
      simp [hblk4, Mem.inSubBounds, argvArrayBlk, Mem.encodeNull]
      rfl

end Curl.Final
