import Curl.Contract

/-!
# Non-Vacuity Witnesses for `Curl.safety` (`Curl.NonVacuity`)

Proves with zero unproven assumptions that:
1. `safety_nonvacuous`: `Curl.safety`'s hypotheses (`ToolMainInternalDeps`) are genuinely
   inhabited on `Curl.Code.tus ++ [stubExtraTU]` and yield an unconditional `Spec.ContractSafety`.
2. `contract_pre_satisfiable`: realistic entry memory, OS state, globals, and
   `main(1, ["curl", NULL])` arguments satisfy every entry hypothesis of `Spec.ContractSafety`.
-/

namespace Curl.NonVacuity

open Core Semantics Spec Logic.Soundness Curl.IrisProof

/-- Unconditional non-vacuity witness for `Curl.safety` on `Curl.Code.tus ++ [stubExtraTU]`. -/
theorem safety_nonvacuous :
    ContractSafety (Curl.Code.tus ++ [stubExtraTU]) Curl.Code.contracts Libc.call 64 :=
  Curl.IrisProof.safety_nonvacuous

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

private def roBytesBlk (bs : List UInt8) (ba : Nat) (hpos : 0 < ba) (hlt : bs.length < ptrDiffLimit) : Block where
  size := bs.length
  align := 1
  perm := .ro
  domain := .global
  baseAddr := ba
  byteArr := Array.ofFn (n := bs.length) (fun i => .byte (bs[i.val]'i.isLt))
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
  baseAddr := 0x8000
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
  baseAddr := 0x7000
  byteArr := Array.ofFn (n := 16) (fun i =>
    if i.val < 8 then (Mem.encodePtr 7 0 ⟨0, 5, by decide⟩).getD i.val (.byte 0)
    else .byte 0)
  bytesLen := Array.size_ofFn
  sizeLt := by decide
  alignPos := by decide
  basePos := by decide
  baseAligned := by decide

private def errnoBlkDef : Block where
  size := 4
  align := 4
  perm := .rw
  domain := .global
  baseAddr := 0x9000
  byteArr := Array.ofFn (n := 4) (fun _ => .byte 0)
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
for `Curl.Code.tus ++ [Curl.IrisProof.stubExtraTU]`. -/
theorem contract_pre_satisfiable :
    let prog := linkTUs (Curl.Code.tus ++ [stubExtraTU])
    ∀ c ∈ Curl.Code.contracts,
      ∃ (globals : GlobalAddrEnv) (m : Mem) (os : OSState) (args : List Val),
        (os.sigHandlers = [] ∧ os.sigActive = []) ∧
        m.stackDepth + 64 ≤ m.maxStackDepth ∧
        Eval.StaticInitOk prog m ∧
        Eval.GlobalInitOk prog globals m ∧
        Eval.ErrnoInitOk globals m os ∧
        args.length = c.paramTys.length ∧
        (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy prog.tags ty v) ∧
        interpSpecProp m args none c.pre := by
  dsimp only
  intro c hc
  simp only [Curl.Code.contracts, List.mem_singleton] at hc
  subst hc
  let prog := linkTUs (Curl.Code.tus ++ [stubExtraTU])
  let strs := Core.collectProgStrs prog
  have hStrLt : ∀ i (hi : i < strs.length), (strs[i]'hi).length + 1 < ptrDiffLimit := by
    intro i hi
    have hmax : ∀ bs ∈ strs, bs.length + 1 < ptrDiffLimit := by decide +kernel
    exact hmax (strs[i]'hi) (List.getElem_mem hi)
  let gBlk : Nat → Block := fun idx =>
    zeroPtrBlk .global ((idx + 1) * 0x1000) (by omega) (by omega)
  let upBlk : Block := roBytesBlk Strcase.toupperTable 0x2000 (by decide)
    (by simp [Strcase.toupperTable]; decide)
  let loBlk : Block := roBytesBlk Strcase.tolowerTable 0x3000 (by decide)
    (by simp [Strcase.tolowerTable]; decide)
  let hexBlk : Block := roBytesBlk Strparse.hexAsciiTable 0xA000 (by decide)
    (by simp [Strparse.hexAsciiTable]; decide)
  let maxHi : Nat := (10 + strs.length + 2) * 0x1000 + ptrDiffLimit
  let m : Mem := {
    blockArr := Array.ofFn (n := 10 + strs.length) fun idx =>
      let b := idx.val
      if b = 0 then some (gBlk 0)
      else if b = 1 then some upBlk
      else if b = 2 then some loBlk
      else if 3 ≤ b ∧ b ≤ 5 then some (gBlk b)
      else if b = 6 then some argvArrayBlk
      else if b = 7 then some argv0Blk
      else if b = 8 then some errnoBlkDef
      else if b = 9 then some hexBlk
      else if h : 10 ≤ b ∧ b - 10 < strs.length then
        some (roStrBlk (strs[b - 10]'h.2) ((b + 1) * 0x1000) (by omega) (hStrLt (b - 10) h.2))
      else none
    hiAddr := maxHi
    hiAddrInv := by
      intro i hi blk hget
      rw [Array.getElem_ofFn] at hget
      by_cases h0 : i = 0
      · subst h0; simp only [↓reduceIte, Option.some.injEq] at hget; subst hget
        simp only [gBlk, zeroPtrBlk, maxHi]; omega
      · by_cases h1 : i = 1
        · subst h1; simp only [h0, ↓reduceIte, Option.some.injEq] at hget; subst hget
          simp only [upBlk, roBytesBlk, Strcase.toupperTable, List.length_map, List.length_range, maxHi]; omega
        · by_cases h2 : i = 2
          · subst h2; simp only [h0, h1, ↓reduceIte, Option.some.injEq] at hget; subst hget
            simp only [loBlk, roBytesBlk, Strcase.tolowerTable, List.length_map, List.length_range, maxHi]; omega
          · by_cases h35 : 3 ≤ i ∧ i ≤ 5
            · simp only [h0, h1, h2, h35, and_self, ↓reduceIte, Option.some.injEq] at hget; subst hget
              simp only [gBlk, zeroPtrBlk, maxHi]; omega
            · by_cases h6 : i = 6
              · subst h6; simp only [h0, h1, h2, h35, ↓reduceIte, Option.some.injEq] at hget; subst hget
                simp only [argvArrayBlk, maxHi]; omega
              · by_cases h7 : i = 7
                · subst h7; simp only [h0, h1, h2, h35, h6, ↓reduceIte, Option.some.injEq] at hget; subst hget
                  simp only [argv0Blk, maxHi]; omega
                · by_cases h8 : i = 8
                  · subst h8; simp only [h0, h1, h2, h35, h6, h7, ↓reduceIte, Option.some.injEq] at hget; subst hget
                    simp only [errnoBlkDef, maxHi]; omega
                  · by_cases h9 : i = 9
                    · subst h9; simp only [h0, h1, h2, h35, h6, h7, h8, ↓reduceIte, Option.some.injEq] at hget; subst hget
                      simp only [hexBlk, roBytesBlk, Strparse.hexAsciiTable, maxHi]; decide +kernel
                    · by_cases h10 : 10 ≤ i ∧ i - 10 < strs.length
                      · simp only [h0, h1, h2, h35, h6, h7, h8, h9, ↓reduceIte, h10, and_self, ↓reduceDIte,
                          Option.some.injEq] at hget; subst hget
                        have hltS := hStrLt (i - 10) h10.2
                        simp only [roStrBlk, maxHi] at *; omega
                      · simp only [h0, h1, h2, h35, h6, h7, h8, h9, ↓reduceIte, h10, ↓reduceDIte] at hget; cases hget
    stackDepth := 0
    maxStackDepth := 1024
    strPoolMap := (strs.zipIdx 10).foldr (fun p mp => mp.insert p.1 p.2) {}
  }
  have hmBlocks : ∀ b (hb : b < 10 + strs.length),
      m.blocks b =
        if b = 0 then some (gBlk 0)
        else if b = 1 then some upBlk
        else if b = 2 then some loBlk
        else if 3 ≤ b ∧ b ≤ 5 then some (gBlk b)
        else if b = 6 then some argvArrayBlk
        else if b = 7 then some argv0Blk
        else if b = 8 then some errnoBlkDef
        else if b = 9 then some hexBlk
        else if h : 10 ≤ b ∧ b - 10 < strs.length then
          some (roStrBlk (strs[b - 10]'h.2) ((b + 1) * 0x1000) (by omega) (hStrLt (b - 10) h.2))
        else none := by
    intro b hb
    simp [m, Mem.blocks, Array.getD, hb, Array.getElem_ofFn]
  let filePtrTy : CTy := .ptr (.structTy "_IO_FILE")
  let mapTy : CTy := .array (.const_ (.int .u8)) 256
  let hexTy : CTy := .array (.const_ (.int .u8)) 55
  let globals : GlobalAddrEnv :=
    (((((({} : GlobalAddrEnv).insert ⟨none, "tool_stderr"⟩ (0, filePtrTy)).insert
      ⟨none, "Curl_touppermap"⟩ (1, mapTy)).insert ⟨none, "Curl_tolowermap"⟩ (2, mapTy)).insert
      ⟨none, "curlx_hexasciitable"⟩ (9, hexTy)).insert
      ⟨none, "stdin"⟩ (3, filePtrTy)).insert ⟨none, "stdout"⟩ (4, filePtrTy) |>.insert
      ⟨none, "stderr"⟩ (5, filePtrTy)
  let argvVal : Val := .ptr 6 0 ⟨0, 16, by decide⟩
  let args : List Val := [.int .i32 (BitVec.ofInt 32 1), argvVal]
  refine ⟨globals, m, { errnoBlk := 8 }, args, ⟨rfl, rfl⟩, by simp [m], ?_, ?_, ?_, rfl, ?_, ?_⟩
  · -- `StaticInitOk`
    intro bs hbs
    obtain ⟨idx, hlt, hget, hmp⟩ := strPool_foldr_zipIdx strs 10 bs hbs
    have heq : strs[idx]'hlt = bs := by rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
    let ba : Nat := (10 + idx + 1) * 0x1000
    refine ⟨10 + idx, hmp, roStrBlk bs ba (by omega) (heq ▸ hStrLt idx hlt), ?_, rfl, rfl, rfl, ?_, ?_⟩
    · rw [hmBlocks (10 + idx) (by omega)]
      have h0 : ¬(10 + idx = 0) := by omega
      have h1 : ¬(10 + idx = 1) := by omega
      have h2 : ¬(10 + idx = 2) := by omega
      have h35 : ¬(3 ≤ 10 + idx ∧ 10 + idx ≤ 5) := by omega
      have h6 : ¬(10 + idx = 6) := by omega
      have h7 : ¬(10 + idx = 7) := by omega
      have h8 : ¬(10 + idx = 8) := by omega
      have h9 : ¬(10 + idx = 9) := by omega
      have h10 : 10 ≤ 10 + idx ∧ (10 + idx) - 10 < strs.length := ⟨by omega, by omega⟩
      simp only [h0, h1, h2, h35, h6, h7, h8, h9, ↓reduceIte, h10]
      have hsub : (10 + idx) - 10 = idx := by omega
      have hro : ∀ (s1 s2 : List UInt8) (hp0 hp0' : 0 < ba) (hp1 : s1.length + 1 < ptrDiffLimit)
          (hp2 : s2.length + 1 < ptrDiffLimit), s1 = s2 → roStrBlk s1 ba hp0 hp1 = roStrBlk s2 ba hp0' hp2 := by
        intro s1 s2 hp0 hp0' hp1 hp2 hs; subst hs; rfl
      exact congrArg some (hro _ _ _ _ _ _ (by simp [hsub, heq]))
    · intro i hi
      simp [roStrBlk, Block.bytes, Array.getD, (by omega : i < bs.length + 1), Array.getElem_ofFn, hi]
    · simp [roStrBlk, Block.bytes, Array.getD, Array.getElem_ofFn]
  · -- `GlobalInitOk`
    have hReadNull : ∀ b, (b = 3 ∨ b = 4 ∨ b = 5) →
        m.readTyped prog.tags b 0 (Mem.fullSubObj (gBlk b)) filePtrTy = some .null := by
      intro b hbEq
      have hb : m.blocks b = some (gBlk b) := by
        rcases hbEq with rfl | rfl | rfl <;> (rw [hmBlocks _ (by omega)]; rfl)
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
    have hUpEval : evalPureConstBytes prog.tags Curl.Code.All.Lib__strcase.tu.globals[0]! =
        some Strcase.toupperTable :=
      (Logic.evalPureConstBytes_noTags prog.tags Curl.Code.All.Lib__strcase.tu.globals[0]! rfl).trans (by decide +kernel)
    have hLoEval : evalPureConstBytes prog.tags Curl.Code.All.Lib__strcase.tu.globals[1]! =
        some Strcase.tolowerTable :=
      (Logic.evalPureConstBytes_noTags prog.tags Curl.Code.All.Lib__strcase.tu.globals[1]! rfl).trans (by decide +kernel)
    have hHexEval : evalPureConstBytes prog.tags Curl.Code.All.Lib__curlx__strparse.tu.globals[0]! =
        some Strparse.hexAsciiTable :=
      (Logic.evalPureConstBytes_noTags prog.tags Curl.Code.All.Lib__curlx__strparse.tu.globals[0]! rfl).trans (by decide +kernel)
    refine ⟨[0, 1, 2, 9, 3, 4, 5], rfl, by decide, ?_⟩
    intro i hi
    match i with
    | 0 =>
      refine ⟨rfl, gBlk 0, by show m.blocks 0 = some (gBlk 0); rw [hmBlocks 0 (by omega)]; rfl, rfl, rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk], ?_⟩
      intro j hj; simp [gBlk, zeroPtrBlk, Block.bytes, Array.getD, Array.getElem_ofFn]; exact hj
    | 1 =>
      refine ⟨rfl, upBlk, by show m.blocks 1 = some upBlk; rw [hmBlocks 1 (by omega)]; rfl, rfl, rfl, rfl,
        by show Strcase.toupperTable.length = 256; simp [Strcase.toupperTable], rfl, Nat.mod_one _,
        Strcase.toupperTable.map .byte, evalPureConstInit_sound prog globals m _ _ _ hUpEval,
        by simp [upBlk, roBytesBlk, Strcase.toupperTable], ?_⟩
      intro j hj
      have hj' : j < Strcase.toupperTable.length := hj
      simp [upBlk, roBytesBlk, Block.bytes, Array.getD, Array.getElem_ofFn, hj', List.getD_eq_getElem?_getD]
    | 2 =>
      refine ⟨rfl, loBlk, by show m.blocks 2 = some loBlk; rw [hmBlocks 2 (by omega)]; rfl, rfl, rfl, rfl,
        by show Strcase.tolowerTable.length = 256; simp [Strcase.tolowerTable], rfl, Nat.mod_one _,
        Strcase.tolowerTable.map .byte, evalPureConstInit_sound prog globals m _ _ _ hLoEval,
        by simp [loBlk, roBytesBlk, Strcase.tolowerTable], ?_⟩
      intro j hj
      have hj' : j < Strcase.tolowerTable.length := hj
      simp [loBlk, roBytesBlk, Block.bytes, Array.getD, Array.getElem_ofFn, hj', List.getD_eq_getElem?_getD]
    | 3 =>
      refine ⟨rfl, hexBlk, by show m.blocks 9 = some hexBlk; rw [hmBlocks 9 (by omega)]; rfl, rfl, rfl, rfl,
        by show Strparse.hexAsciiTable.length = 55; decide, rfl, Nat.mod_one _,
        Strparse.hexAsciiTable.map .byte, evalPureConstInit_sound prog globals m _ _ _ hHexEval,
        by simp [hexBlk, roBytesBlk, Strparse.hexAsciiTable], ?_⟩
      intro j hj
      have hj' : j < Strparse.hexAsciiTable.length := hj
      simp [hexBlk, roBytesBlk, Block.bytes, Array.getD, Array.getElem_ofFn, hj', List.getD_eq_getElem?_getD]
    | 4 =>
      exact ⟨rfl, gBlk 3, by show m.blocks 3 = some (gBlk 3); rw [hmBlocks 3 (by omega)]; rfl, rfl, rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk],
        .null, .inl rfl, hReadNull 3 (.inl rfl)⟩
    | 5 =>
      exact ⟨rfl, gBlk 4, by show m.blocks 4 = some (gBlk 4); rw [hmBlocks 4 (by omega)]; rfl, rfl, rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk],
        .null, .inl rfl, hReadNull 4 (.inr (.inl rfl))⟩
    | 6 =>
      exact ⟨rfl, gBlk 5, by show m.blocks 5 = some (gBlk 5); rw [hmBlocks 5 (by omega)]; rfl, rfl, rfl, rfl, rfl, rfl, by simp [gBlk, zeroPtrBlk],
        .null, .inl rfl, hReadNull 5 (.inr (.inr rfl))⟩
  · -- `ErrnoInitOk`
    refine ⟨?_, errnoBlkDef, by show m.blocks 8 = some errnoBlkDef; rw [hmBlocks 8 (by omega)]; rfl,
      rfl, rfl, rfl, rfl, rfl, by decide, ?_⟩
    · intro sym b ty hget
      simp only [globals, Std.TreeMap.getElem?_insert] at hget
      repeat (split at hget; · (cases hget; decide))
      simp at hget
    · intro i hi
      simp [errnoBlkDef, Block.bytes, Array.getD, hi, Array.getElem_ofFn]
  · -- `ValHasCTy`
    intro ty v hm
    simp only [args, Curl.Code.mainContract, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> trivial
  · -- `interpSpecProp m args none (argc >= 0 && posix_argv(argc, argv))`
    have hblk6 : m.blocks 6 = some argvArrayBlk := by rw [hmBlocks 6 (by omega)]; rfl
    have hblk7 : m.blocks 7 = some argv0Blk := by rw [hmBlocks 7 (by omega)]; rfl
    refine ⟨⟨1, 0, rfl, rfl, by omega⟩, ?_⟩
    refine ⟨1, 6, 0, ⟨0, 16, by decide⟩, argvArrayBlk, rfl, by omega, rfl, hblk6, rfl, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨Mem.encodePtr 7 0 ⟨0, 5, by decide⟩, 7, 0, ⟨0, 5, by decide⟩, 4, argv0Blk, ?_, ?_, hblk7, rfl, ?_⟩
      · unfold Mem.readBytes
        simp [hblk6, Mem.inSubBounds, argvArrayBlk, Block.bytes, Array.getD, Array.getElem_ofFn, Mem.encodePtr]
        rfl
      · rfl
      · unfold Mem.strlenAt
        simp [hblk7, argv0Blk, argv0Bytes, Mem.strlenAt.go, Block.bytes, Array.getD, Array.getElem_ofFn]
        decide
    · refine ⟨Mem.encodeNull, ?_, rfl⟩
      unfold Mem.readBytes
      simp [hblk6, Mem.inSubBounds, argvArrayBlk, Block.bytes, Array.getD, Array.getElem_ofFn, Mem.encodeNull]
      rfl

end Curl.NonVacuity
