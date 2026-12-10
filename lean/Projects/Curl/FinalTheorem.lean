import Logic.Soundness
import Libc
import Curl.Proof

/-!
# Final Soundness Assembly for `Curl` (`Curl.FinalTheorem`)

Plugs concrete `Logic.Soundness.c99Logic` + `Logic.Soundness.LibcSound` into
`Curl.Proof` via `adequacy`:
- Unconditionally verified: mechanically translated `src/tool_main.c:main_checkfds`,
  `src/tool_stderr.c:tool_init_stderr`, `lib/curlx/timediff.c:{curlx_mstotv, curlx_tvtoms}`,
  `lib/curlx/strcopy.c:curlx_strcopy`, all 12 core functions of `lib/curlx/dynbuf.c`
  (`dynbuf_suite_sound`), and POSIX/libc external axioms (`fcntl`, `open`, `signal`,
  `c99AllocAxioms`, `c99MemStrAxioms`).
- `Curl.Final.safety` proves `Spec.ContractSafety (Curl.Code.tus ++ extraTUs) Curl.Code.contracts`
  modularly for ANY linked continuation `extraTUs` supplying the remaining 4 internal callees
  (`errorf`, `globalconf_init`, `operate`, `globalconf_free`).
- `Curl.Final.safety_nonvacuous` proves with ZERO unproven assumptions that `Curl.Final.safety`'s
  hypotheses (including `ToolMainInternalDeps`) are inhabited and yield a concrete
  `Spec.ContractSafety` instance where `main` runs end-to-end without UB.
- `Curl.Final.contract_pre_satisfiable` explicitly witnesses realistic entry states
  (`argc = 1`, `argv = ["curl", NULL]`, distinct non-zero aligned block addresses) satisfying
  every entry hypothesis of `Spec.ContractSafety`.
-/

namespace Curl.Final

open Core Semantics Spec Logic.Soundness Curl.Proof.ToolMain Curl.Proof.DynbufAuto Curl.Math.Dynbuf

/-- Modular whole-program safety theorem for `Curl.Code.tus ++ extraTUs`:
discharges `main_checkfds`, `tool_init_stderr`, `fcntl`, `open`, and `signal` unconditionally
and quantifies over any continuation `extraTUs` supplying the remaining 4 internal callees
(`errorf`, `globalconf_init`, `operate`, `globalconf_free`). -/
theorem safety (extraTUs : List TranslationUnit)
    (hExtFcntl : (linkTUs extraTUs).findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : (linkTUs extraTUs).findFn? ⟨none, "open"⟩ = none)
    (hExtSignal : (linkTUs extraTUs).findFn? ⟨none, "signal"⟩ = none)
    (hNoStderr : extraTUs.all (fun t => t.globals.all (fun g => g.sym != ⟨none, "stderr"⟩)) = true)
    (deps : ToolMainInternalDeps (c99Logic (extRel Libc.call)) (linkTUs (Curl.Code.tus ++ extraTUs))) :
    ContractSafety (Curl.Code.tus ++ extraTUs) Curl.Code.contracts Libc.call :=
  adequacy (Curl.Code.tus ++ extraTUs) Curl.Code.contracts Libc.call
    (Curl.Proof.curl_all_contracts_abstract (c99Logic (extRel Libc.call)) extraTUs
      hExtFcntl hExtOpen hExtSignal hNoStderr
      libcValid_fcntl_getfd
      libcValid_open_cstr
      libcValid_signal_ign
      deps)

/-- Unconditional non-vacuity witness for `Curl.Final.safety`: proves that `safety`'s
hypotheses (including `ToolMainInternalDeps`) are genuinely inhabitable and yield a concrete
`Spec.ContractSafety` theorem on `Curl.Code.tus ++ [Curl.Proof.stubExtraTU]`. -/
theorem safety_nonvacuous :
    ContractSafety (Curl.Code.tus ++ [Curl.Proof.stubExtraTU]) Curl.Code.contracts Libc.call :=
  safety [Curl.Proof.stubExtraTU] rfl rfl rfl rfl
    (Curl.Proof.curl_stub_deps_valid (c99Logic (extRel Libc.call)))

/-- Concrete soundness instantiation of all 12 verified `lib/curlx/dynbuf.c` functions on
`linkTUs Curl.Code.tus` against `Semantics.step` + `Libc.call` (discharging `c99AllocAxioms`
and `c99MemStrAxioms` unconditionally with zero unproven assumptions). -/
theorem dynbuf_suite_sound
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bp : Nat) (offp : Int) (lop hip : Nat) (oldPlen : Option Logic.Interface.AbsVal)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add str : List UInt8) :
    let L := c99Logic (extRel Libc.call)
    let prog := linkTUs Curl.Code.tus
    L.FnValid prog ⟨none, "curlx_dyn_init"⟩ (dynInitSummary L prog.tags b off lo hi) ∧
    L.FnValid prog ⟨none, "curlx_dyn_free"⟩ (dynFreeSummary L prog.tags b off lo hi m) ∧
    L.FnValid prog ⟨none, "curlx_dyn_reset"⟩ (dynResetSummary L prog.tags b off lo hi m) ∧
    L.FnValid prog ⟨none, "curlx_dyn_ptr"⟩ (dynPtrSummary L prog.tags b off lo hi m) ∧
    L.FnValid prog ⟨none, "curlx_dyn_uptr"⟩ (dynUptrSummary L prog.tags b off lo hi m) ∧
    L.FnValid prog ⟨none, "curlx_dyn_len"⟩ (dynLenSummary L prog.tags b off lo hi m) ∧
    L.FnValid prog ⟨none, "curlx_dyn_take"⟩
      (dynTakeSummary L prog.tags b off lo hi m bp offp lop hip oldPlen) ∧
    L.FnValid prog ⟨none, "curlx_dyn_setlen"⟩ (dynSetlenSummary L prog.tags b off lo hi m) ∧
    L.FnValid prog ⟨none, "curlx_dyn_tail"⟩ (dynTailSummary L prog.tags b off lo hi m) ∧
    L.FnValid prog ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩
      (dynNappendSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add) ∧
    L.FnValid prog ⟨none, "curlx_dyn_addn"⟩
      (dynAddnSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add) ∧
    L.FnValid prog ⟨none, "curlx_dyn_add"⟩
      (dynAddSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc str) :=
  let L := c99Logic (extRel Libc.call)
  ⟨Curl.Proof.curl_dyn_init_valid L b off lo hi,
   Curl.Proof.curl_dyn_free_valid L b off lo hi m c99AllocAxioms,
   Curl.Proof.curl_dyn_reset_valid L b off lo hi m,
   Curl.Proof.curl_dyn_ptr_valid L b off lo hi m,
   Curl.Proof.curl_dyn_uptr_valid L b off lo hi m,
   Curl.Proof.curl_dyn_len_valid L b off lo hi m,
   Curl.Proof.curl_dyn_take_valid L b off lo hi m bp offp lop hip oldPlen,
   Curl.Proof.curl_dyn_setlen_valid L b off lo hi m,
   Curl.Proof.curl_dyn_tail_valid L b off lo hi m c99MemStrAxioms,
   Curl.Proof.curl_dyn_nappend_valid L b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add
     c99AllocAxioms c99MemStrAxioms,
   Curl.Proof.curl_dyn_addn_valid L b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add
     c99AllocAxioms c99MemStrAxioms,
   Curl.Proof.curl_dyn_add_valid L b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc str
     c99AllocAxioms c99MemStrAxioms⟩

private def zeroPtrBlk (dom : AllocDomain) (ba : Nat) (hpos : 0 < ba) (hba : ba % 8 = 0) : Block where
  size := 8
  align := 8
  perm := .rw
  domain := dom
  baseAddr := ba
  byteArr := Array.ofFn (n := 8) (fun _ => .byte 0)
  bytesLen := Array.size_ofFn
  sizeLt := by decide
  alignPos := by decide
  basePos := hpos
  baseAligned := hba

private def roStrBlk (bs : List UInt8) (ba : Nat) (hpos : 0 < ba) (hlt : bs.length + 1 < ptrDiffLimit) : Block where
  size := bs.length + 1
  align := 1
  perm := .ro
  domain := .global
  baseAddr := ba
  byteArr := Array.ofFn (n := bs.length + 1) (fun i => if h : i.val < bs.length then .byte (bs[i.val]'h) else .byte 0)
  bytesLen := Array.size_ofFn
  sizeLt := hlt
  alignPos := by decide
  basePos := hpos
  baseAligned := Nat.mod_one _

private def argv0Bytes : List UInt8 := "curl".toUTF8.data.toList

private def argv0Blk : Block where
  size := 5
  align := 1
  perm := .rw
  domain := .stack
  baseAddr := 0x6000
  byteArr := Array.ofFn (n := 5) (fun i => if h : i.val < argv0Bytes.length then .byte (argv0Bytes[i.val]'h) else .byte 0)
  bytesLen := Array.size_ofFn
  sizeLt := by decide
  alignPos := by decide
  basePos := by decide
  baseAligned := Nat.mod_one _

private def argvArrayBlk : Block where
  size := 16
  align := 8
  perm := .rw
  domain := .stack
  baseAddr := 0x5000
  byteArr := Array.ofFn (n := 16) (fun i =>
    if i.val < 8 then (Mem.encodePtr 5 0 ⟨0, 5, by decide⟩).getD i.val (.byte 0)
    else .byte 0)
  bytesLen := Array.size_ofFn
  sizeLt := by decide
  alignPos := by decide
  basePos := by decide
  baseAligned := by decide

private theorem strPool_foldr_zipIdx (xs : List (List UInt8)) :
    ∀ (base : Nat) (bs : List UInt8), bs ∈ xs →
      ∃ idx, idx < xs.length ∧ xs[idx]? = some bs ∧
        ((xs.zipIdx base).foldr (fun p mp => mp.insert p.1 p.2) ({} : Std.TreeMap (List UInt8) BlockId))[bs]? = some (base + idx) := by
  induction xs with
  | nil => intro _ _ h; cases h
  | cons x rest ih =>
    intro base bs h
    simp only [List.zipIdx_cons, List.foldr_cons, Std.TreeMap.getElem?_insert]
    by_cases hxb : x = bs
    · subst hxb
      refine ⟨0, Nat.zero_lt_succ _, rfl, ?_⟩
      simp [Std.ReflCmp.compare_self]
    · have hne : compare x bs ≠ .eq := fun he => hxb (Std.LawfulEqCmp.eq_of_compare he)
      simp only [hne, ↓reduceIte]
      have hmem : bs ∈ rest := by
        simp only [List.mem_cons] at h
        exact h.resolve_left (Ne.symm hxb)
      obtain ⟨idx, hlt, hget, hmp⟩ := ih (base + 1) bs hmem
      refine ⟨idx + 1, Nat.succ_lt_succ hlt, hget, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hmp

/-- Non-vacuity witness for entry preconditions: there exist realistic concrete memory `m`
(distinct non-zero aligned base addresses), OS state, global environment, and
`main(1, ["curl", NULL])` arguments satisfying every entry hypothesis of `Spec.ContractSafety`
for `Curl.Code.tus ++ [Curl.Proof.stubExtraTU]`. -/
theorem contract_pre_satisfiable :
    let prog := linkTUs (Curl.Code.tus ++ [Curl.Proof.stubExtraTU])
    ∀ c ∈ Curl.Code.contracts,
      ∃ (globals : GlobalAddrEnv) (m : Mem) (os : OSState) (args : List Val),
        (os.sigHandlers = [] ∧ os.sigActive = []) ∧
        m.stackDepth + 64 ≤ m.maxStackDepth ∧
        Eval.StaticInitOk prog m ∧
        Eval.GlobalInitOk prog globals m ∧
        args.length = c.paramTys.length ∧
        (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy prog.tags ty v) ∧
        interpSpecProp m args none c.pre := by
  dsimp only
  intro c hc
  simp only [Curl.Code.contracts, List.mem_singleton] at hc
  subst hc
  let prog := linkTUs (Curl.Code.tus ++ [Curl.Proof.stubExtraTU])
  let strs := Core.collectProgStrs prog
  have hStrLt : ∀ i (hi : i < strs.length), (strs[i]'hi).length + 1 < ptrDiffLimit := by
    intro i hi
    have hmax : ∀ bs ∈ strs, bs.length + 1 < ptrDiffLimit := by decide
    exact hmax (strs[i]'hi) (List.getElem_mem hi)
  let gBlk : Nat → Block := fun idx =>
    zeroPtrBlk .global ((idx + 1) * 0x1000) (by omega) (by omega)
  let maxHi : Nat := (10 + strs.length + 2) * 0x1000 + ptrDiffLimit
  let m : Mem := {
    blockArr := Array.ofFn (n := 10 + strs.length) fun idx =>
      let b := idx.val
      if b < 4 then some (gBlk b)
      else if b == 4 then some argvArrayBlk
      else if b == 5 then some argv0Blk
      else if h : 10 ≤ b ∧ b - 10 < strs.length then
        some (roStrBlk (strs[b - 10]'h.2) ((b + 1) * 0x1000) (by omega) (hStrLt (b - 10) h.2))
      else none
    hiAddr := maxHi
    hiAddrInv := by
      intro i hi blk hget
      rw [Array.getElem_ofFn] at hget
      by_cases h1 : i < 4
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hget; subst hget
        simp only [gBlk, zeroPtrBlk, maxHi]; omega
      · by_cases h2 : i == 4
        · simp only [h1, ↓reduceIte, h2, Option.some.injEq] at hget; subst hget
          simp only [argvArrayBlk, maxHi]; omega
        · by_cases h3 : i == 5
          · simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, h3, Option.some.injEq] at hget; subst hget
            simp only [argv0Blk, maxHi]; omega
          · by_cases h4 : 10 ≤ i ∧ i - 10 < strs.length
            · simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, h3, h4, and_self, ↓reduceDIte, Option.some.injEq] at hget; subst hget
              have hltS := hStrLt (i - 10) h4.2
              simp only [roStrBlk, maxHi] at *; omega
            · simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, h3, h4, ↓reduceDIte] at hget; cases hget
    stackDepth := 0
    maxStackDepth := 1024
    strPoolMap := (strs.zipIdx 10).foldr (fun p mp => mp.insert p.1 p.2) {}
  }
  have hmBlocks : ∀ b (hb : b < 10 + strs.length),
      m.blocks b =
        if b < 4 then some (gBlk b)
        else if b == 4 then some argvArrayBlk
        else if b == 5 then some argv0Blk
        else if h : 10 ≤ b ∧ b - 10 < strs.length then
          some (roStrBlk (strs[b - 10]'h.2) ((b + 1) * 0x1000) (by omega) (hStrLt (b - 10) h.2))
        else none := by
    intro b hb
    simp [m, Mem.blocks, Array.getD, hb, Array.getElem_ofFn]
  let filePtrTy : CTy := .ptr (.structTy "_IO_FILE")
  let globals : GlobalAddrEnv :=
    ((({} : GlobalAddrEnv).insert ⟨none, "tool_stderr"⟩ (0, filePtrTy)).insert
      ⟨none, "stdin"⟩ (1, filePtrTy)).insert ⟨none, "stdout"⟩ (2, filePtrTy) |>.insert
      ⟨none, "stderr"⟩ (3, filePtrTy)
  let argvVal : Val := .ptr 4 0 ⟨0, 16, by decide⟩
  let args : List Val := [.int .i32 (BitVec.ofInt 32 1), argvVal]
  refine ⟨globals, m, { errnoBlk := 0 }, args, ⟨rfl, rfl⟩, by simp [m], ?_, ?_, rfl, ?_, ?_⟩
  · -- `StaticInitOk`
    intro bs hbs
    obtain ⟨idx, hlt, hget, hmp⟩ := strPool_foldr_zipIdx strs 10 bs hbs
    have heq : strs[idx]'hlt = bs := by rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
    let ba : Nat := (10 + idx + 1) * 0x1000
    refine ⟨10 + idx, hmp, roStrBlk bs ba (by omega) (heq ▸ hStrLt idx hlt), ?_, rfl, rfl, rfl, ?_, ?_⟩
    · rw [hmBlocks (10 + idx) (by omega)]
      have h1 : ¬ (10 + idx < 4) := by omega
      have h2 : (10 + idx == 4) = false := beq_false_of_ne (by omega)
      have h3 : (10 + idx == 5) = false := beq_false_of_ne (by omega)
      have h4 : 10 ≤ 10 + idx ∧ (10 + idx) - 10 < strs.length := ⟨by omega, by omega⟩
      simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, h3, h4]
      have hsub : (10 + idx) - 10 = idx := by omega
      have hro : ∀ (s1 s2 : List UInt8) (hp0 hp0' : 0 < ba) (hp1 : s1.length + 1 < ptrDiffLimit)
          (hp2 : s2.length + 1 < ptrDiffLimit), s1 = s2 → roStrBlk s1 ba hp0 hp1 = roStrBlk s2 ba hp0' hp2 := by
        intro s1 s2 hp0 hp0' hp1 hp2 hs; subst hs; rfl
      exact congrArg some (hro _ _ _ _ _ _ (by simp [hsub, heq]))
    · intro i hi
      simp [roStrBlk, Block.bytes, Array.getD, (by omega : i < bs.length + 1), Array.getElem_ofFn, hi]
    · simp [roStrBlk, Block.bytes, Array.getD, Array.getElem_ofFn]
  · -- `GlobalInitOk`
    have hReadNull : ∀ b (hbLt : b < 4),
        m.readTyped prog.tags b 0 (Mem.fullSubObj (gBlk b)) filePtrTy = some .null := by
      intro b hbLt
      have hb : m.blocks b = some (gBlk b) := by
        rw [hmBlocks b (Nat.lt_of_lt_of_le hbLt (by omega))]
        simp [hbLt]
      have hal : Mem.isAligned (gBlk b) 0 (alignofTy prog.tags filePtrTy.unqual) = true := by
        simp only [Mem.isAligned, gBlk, zeroPtrBlk, filePtrTy, CTy.unqual, alignofTy,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨by decide, by decide⟩, ?_⟩
        have hz : (0 : Int64).toInt.toNat = 0 := rfl
        rw [hz, Nat.add_zero]
        omega
      unfold Mem.readTyped Mem.readBytes
      simp only [hb, bind, Option.bind, pure, Pure.pure, filePtrTy, CTy.unqual, sizeofTy] at hal ⊢
      rw [hal]
      simp [Mem.inSubBounds, Mem.fullSubObj, gBlk, zeroPtrBlk, Block.bytes, Array.getD, Array.getElem_ofFn]
      rfl
    refine ⟨[0, 1, 2, 3], rfl, by decide, ?_⟩
    intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, gBlk 0, by show m.blocks 0 = some (gBlk 0); rw [hmBlocks 0 (by omega)]; rfl, rfl, rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk], ?_⟩
      intro j hj; simp [gBlk, zeroPtrBlk, Block.bytes, Array.getD, Array.getElem_ofFn]; exact hj
    | 1 =>
      exact ⟨rfl, gBlk 1, by show m.blocks 1 = some (gBlk 1); rw [hmBlocks 1 (by omega)]; rfl, rfl, rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk],
        .null, .inl rfl, hReadNull 1 (by omega)⟩
    | 2 =>
      exact ⟨rfl, gBlk 2, by show m.blocks 2 = some (gBlk 2); rw [hmBlocks 2 (by omega)]; rfl, rfl, rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk],
        .null, .inl rfl, hReadNull 2 (by omega)⟩
    | 3 =>
      exact ⟨rfl, gBlk 3, by show m.blocks 3 = some (gBlk 3); rw [hmBlocks 3 (by omega)]; rfl, rfl, rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk],
        .null, .inl rfl, hReadNull 3 (by omega)⟩
  · -- `ValHasCTy`
    intro ty v hm
    simp only [args, Curl.Code.mainContract, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> trivial
  · -- `interpSpecProp m args none (argc >= 0 && posix_argv(argc, argv))`
    have hblk4 : m.blocks 4 = some argvArrayBlk := by rw [hmBlocks 4 (by omega)]; rfl
    have hblk5 : m.blocks 5 = some argv0Blk := by rw [hmBlocks 5 (by omega)]; rfl
    refine ⟨⟨1, 0, rfl, rfl, by omega⟩, ?_⟩
    refine ⟨1, 4, 0, ⟨0, 16, by decide⟩, argvArrayBlk, rfl, by omega, rfl, hblk4, rfl, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨Mem.encodePtr 5 0 ⟨0, 5, by decide⟩, 5, 0, ⟨0, 5, by decide⟩, 4, argv0Blk, ?_, ?_, hblk5, rfl, ?_⟩
      · unfold Mem.readBytes
        simp [hblk4, Mem.inSubBounds, argvArrayBlk, Block.bytes, Array.getD, Array.getElem_ofFn, Mem.encodePtr]
        rfl
      · rfl
      · unfold Mem.strlenAt
        simp [hblk5, argv0Blk, argv0Bytes, Mem.strlenAt.go, Block.bytes, Array.getD, Array.getElem_ofFn]
        decide
    · refine ⟨Mem.encodeNull, ?_, rfl⟩
      unfold Mem.readBytes
      simp [hblk4, Mem.inSubBounds, argvArrayBlk, Block.bytes, Array.getD, Array.getElem_ofFn, Mem.encodeNull]
      rfl

end Curl.Final
