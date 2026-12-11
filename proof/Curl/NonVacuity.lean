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

private def rawGlobalBytes (tags : TypeEnv) (g : GlobalDef) : List MemByte :=
  match g.init?, g.initBytes? with
  | some gi, _ =>
    match evalPureConstInit tags g.ty gi with
    | some ubs => ubs.map .byte
    | none => (evalPureConstMemInit tags g.ty gi).getD []
  | none, none => []
  | none, some bs => bs.map .byte

private def globBlk (tags : TypeEnv) (g : GlobalDef) (ba : Nat)
    (hsz : max 1 (sizeofTy tags g.ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy tags g.ty))
    (hpos : 0 < ba) (hba : ba % max 1 (alignofTy tags g.ty) = 0) : Block where
  size := max 1 (sizeofTy tags g.ty)
  align := max 1 (alignofTy tags g.ty)
  perm := if g.isConst then .ro else .rw
  domain := .global
  baseAddr := ba
  byteArr := Array.ofFn (n := max 1 (sizeofTy tags g.ty)) fun i =>
    (rawGlobalBytes tags g).getD i.val (.byte 0)
  bytesLen := Array.size_ofFn
  sizeLt := hsz
  alignPos := hal
  basePos := hpos
  baseAligned := hba
  roRanges := if g.isConst then [] else Mem.constFieldRanges tags 0 g.ty

private theorem globBlk_bytes (tags : TypeEnv) (g : GlobalDef) (ba : Nat)
    (hsz : max 1 (sizeofTy tags g.ty) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy tags g.ty))
    (hpos : 0 < ba) (hba : ba % max 1 (alignofTy tags g.ty) = 0) (j : Nat)
    (hj : j < max 1 (sizeofTy tags g.ty)) :
    (globBlk tags g ba hsz hal hpos hba).bytes j = (rawGlobalBytes tags g).getD j (.byte 0) := by
  simp [globBlk, Block.bytes, Array.getD, hj, Array.getElem_ofFn]

private noncomputable def globalEntryOk (tags : TypeEnv) (g : GlobalDef) : Bool :=
  let sz := max 1 (sizeofTy tags g.ty)
  let al := max 1 (alignofTy tags g.ty)
  decide (sz < ptrDiffLimit) && decide (0 < al) && decide (0x10000 % al = 0) &&
  match g.init? with
  | some gi =>
    match evalPureConstInit tags g.ty gi with
    | some ubs => decide (ubs.length ≤ sz)
    | none => decide (g = Curl.Code.All.Lib__hash.tu.globals[2]!)
  | none => true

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

private def argv0Blk (ba : Nat) (hpos : 0 < ba) : Block where
  size := 5
  align := 1
  perm := .rw
  domain := .stack
  baseAddr := ba
  byteArr := Array.ofFn (n := 5) (fun i => if h : i.val < argv0Bytes.length then .byte (argv0Bytes[i.val]'h) else .byte 0)
  bytesLen := Array.size_ofFn
  sizeLt := by decide
  alignPos := by decide
  basePos := hpos
  baseAligned := Nat.mod_one _

private def argvArrayBlk (argv0Id : BlockId) (ba : Nat) (hpos : 0 < ba) (hba : ba % 8 = 0) : Block where
  size := 16
  align := 8
  perm := .rw
  domain := .stack
  baseAddr := ba
  byteArr := Array.ofFn (n := 16) (fun i =>
    if i.val < 8 then (Mem.encodePtr argv0Id 0 ⟨0, 5, by decide⟩).getD i.val (.byte 0)
    else .byte 0)
  bytesLen := Array.size_ofFn
  sizeLt := by decide
  alignPos := by decide
  basePos := hpos
  baseAligned := hba

private def errnoBlkDef (ba : Nat) (hpos : 0 < ba) (hba : ba % 4 = 0) : Block where
  size := 4
  align := 4
  perm := .rw
  domain := .global
  baseAddr := ba
  byteArr := Array.ofFn (n := 4) (fun _ => .byte 0)
  bytesLen := Array.size_ofFn
  sizeLt := by decide
  alignPos := by decide
  basePos := hpos
  baseAligned := hba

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

private theorem globMap_foldr_zipIdx (xs : List GlobalDef) :
    (xs.map (·.sym)).Nodup →
    ∀ (base i : Nat) (hi : i < xs.length),
      ((xs.zipIdx base).foldr (fun p mp => mp.insert p.1.sym (p.2, p.1.ty)) ({} : GlobalAddrEnv))[(xs[i]'hi).sym]? =
        some (base + i, (xs[i]'hi).ty) := by
  induction xs with
  | nil => intro _ _ _ hi; cases hi
  | cons g rest ih =>
    intro hnd base i hi
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotmem, hndRest⟩ := hnd
    cases i with
    | zero =>
      simp [Std.ReflCmp.compare_self]
    | succ j =>
      simp only [List.zipIdx_cons, List.foldr_cons, Std.TreeMap.getElem?_insert, List.getElem_cons_succ]
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have hneSym : g.sym ≠ (rest[j]'hj).sym := fun he =>
        hnotmem (he ▸ List.mem_map_of_mem (List.getElem_mem hj))
      have hne : compare g.sym (rest[j]'hj).sym ≠ .eq := fun he =>
        hneSym (Std.LawfulEqCmp.eq_of_compare he)
      simp only [hne, ↓reduceIte]
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih hndRest (base + 1) j hj

private theorem globMap_foldr_zipIdx_lt (xs : List GlobalDef) :
    ∀ (base : Nat) (sym : SymRef) (b : Nat) (ty : CTy),
      ((xs.zipIdx base).foldr (fun p mp => mp.insert p.1.sym (p.2, p.1.ty)) ({} : GlobalAddrEnv))[sym]? =
        some (b, ty) →
      b < base + xs.length := by
  induction xs with
  | nil => intro _ _ _ _ h; simp at h
  | cons g rest ih =>
    intro base sym b ty h
    simp only [List.zipIdx_cons, List.foldr_cons, Std.TreeMap.getElem?_insert] at h
    split at h
    · cases h; simp only [List.length_cons]; omega
    · have := ih (base + 1) sym b ty h; simp only [List.length_cons]; omega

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
  let gs := Core.allInitGlobals prog
  let ng := gs.length
  let strs := Core.collectProgStrs prog
  let stride : Nat := 0x10000
  let filePtrTy : CTy := .ptr (.structTy "_IO_FILE")
  have hGlobNodup : (gs.map (·.sym)).Nodup := by decide +kernel
  have hGlobOk : ∀ g ∈ gs, globalEntryOk prog.tags g = true := by decide +kernel
  have hStdioOk : ∀ g ∈ gs.drop prog.globals.length,
      g.ty = filePtrTy ∧ g.init? = none ∧ g.initBytes? = none := by decide +kernel
  have hStrLt : ∀ i (hi : i < strs.length), (strs[i]'hi).length + 1 < ptrDiffLimit := by
    intro i hi
    have hmax : ∀ bs ∈ strs, bs.length + 1 < ptrDiffLimit := by decide +kernel
    exact hmax (strs[i]'hi) (List.getElem_mem hi)
  have hEntry : ∀ i (hi : i < ng),
      max 1 (sizeofTy prog.tags (gs[i]'hi).ty) < ptrDiffLimit ∧
      0 < max 1 (alignofTy prog.tags (gs[i]'hi).ty) ∧
      stride % max 1 (alignofTy prog.tags (gs[i]'hi).ty) = 0 := by
    intro i hi
    have hok := hGlobOk (gs[i]'hi) (List.getElem_mem hi)
    simp only [globalEntryOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2⟩
  let mkGBlk : ∀ (i : Nat), i < ng → Block := fun i hi =>
    globBlk prog.tags (gs[i]'hi) ((i + 1) * stride)
      (hEntry i hi).1 (hEntry i hi).2.1 (by omega)
      (by rw [Nat.mul_mod, (hEntry i hi).2.2, Nat.mul_zero, Nat.zero_mod])
  let argvArrB : Block := argvArrayBlk (ng + 1) ((ng + 1) * stride) (by omega) (by omega)
  let argv0B : Block := argv0Blk ((ng + 2) * stride) (by omega)
  let errnoB : Block := errnoBlkDef ((ng + 3) * stride) (by omega) (by omega)
  let strBase : Nat := ng + 3
  let maxHi : Nat := (strBase + strs.length + 2) * stride + ptrDiffLimit
  let m : Mem := {
    blockArr := Array.ofFn (n := strBase + strs.length) fun idx =>
      let b := idx.val
      if h : b < ng then some (mkGBlk b h)
      else if b = ng then some argvArrB
      else if b = ng + 1 then some argv0B
      else if b = ng + 2 then some errnoB
      else if hs : strBase ≤ b ∧ b - strBase < strs.length then
        some (roStrBlk (strs[b - strBase]'hs.2) ((b + 1) * stride) (by omega) (hStrLt (b - strBase) hs.2))
      else none
    hiAddr := maxHi
    hiAddrInv := by
      intro i hi blk hget
      rw [Array.getElem_ofFn] at hget
      by_cases hlt : i < ng
      · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hget; subst hget
        have hsz := (hEntry i hlt).1
        simp only [mkGBlk, globBlk, maxHi, strBase] at *; omega
      · by_cases hng : i = ng
        · subst hng; simp only [hlt, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hget; subst hget
          simp only [argvArrB, argvArrayBlk, maxHi, strBase]; omega
        · by_cases hng1 : i = ng + 1
          · subst hng1; simp only [hlt, hng, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hget; subst hget
            simp only [argv0B, argv0Blk, maxHi, strBase]; omega
          · by_cases hng2 : i = ng + 2
            · subst hng2; simp only [hlt, hng, hng1, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hget; subst hget
              simp only [errnoB, errnoBlkDef, maxHi, strBase]; omega
            · by_cases hs : strBase ≤ i ∧ i - strBase < strs.length
              · simp only [hlt, hng, hng1, hng2, ↓reduceDIte, ↓reduceIte, hs, and_self, Option.some.injEq] at hget
                subst hget
                have hltS := hStrLt (i - strBase) hs.2
                simp only [roStrBlk, maxHi, strBase] at *; omega
              · simp only [hlt, hng, hng1, hng2, ↓reduceDIte, ↓reduceIte, hs] at hget; cases hget
    stackDepth := 0
    maxStackDepth := 1024
    strPoolMap := (strs.zipIdx strBase).foldr (fun p mp => mp.insert p.1 p.2) {}
  }
  have hmBlocks : ∀ b (hb : b < strBase + strs.length),
      m.blocks b =
        if h : b < ng then some (mkGBlk b h)
        else if b = ng then some argvArrB
        else if b = ng + 1 then some argv0B
        else if b = ng + 2 then some errnoB
        else if hs : strBase ≤ b ∧ b - strBase < strs.length then
          some (roStrBlk (strs[b - strBase]'hs.2) ((b + 1) * stride) (by omega) (hStrLt (b - strBase) hs.2))
        else none := by
    intro b hb
    simp [m, Mem.blocks, Array.getD, hb, Array.getElem_ofFn]
  let globals : GlobalAddrEnv :=
    (gs.zipIdx 0).foldr (fun p mp => mp.insert p.1.sym (p.2, p.1.ty)) {}
  let argvVal : Val := .ptr ng 0 ⟨0, 16, by decide⟩
  let args : List Val := [.int .i32 (BitVec.ofInt 32 1), argvVal]
  refine ⟨globals, m, { errnoBlk := ng + 2 }, args, ⟨rfl, rfl⟩, by simp [m], ?_, ?_, ?_, rfl, ?_, ?_⟩
  · -- `StaticInitOk`
    intro bs hbs
    obtain ⟨idx, hlt, hget, hmp⟩ := strPool_foldr_zipIdx strs strBase bs hbs
    have heq : strs[idx]'hlt = bs := by rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
    let ba : Nat := (strBase + idx + 1) * stride
    refine ⟨strBase + idx, hmp, roStrBlk bs ba (by omega) (heq ▸ hStrLt idx hlt), ?_, rfl, rfl, rfl, ?_, ?_⟩
    · rw [hmBlocks (strBase + idx) (by omega)]
      have hltNg : ¬(strBase + idx < ng) := by omega
      have hne0 : ¬(strBase + idx = ng) := by omega
      have hne1 : ¬(strBase + idx = ng + 1) := by omega
      have hne2 : ¬(strBase + idx = ng + 2) := by omega
      have hs : strBase ≤ strBase + idx ∧ (strBase + idx) - strBase < strs.length := ⟨by omega, by omega⟩
      simp only [hltNg, hne0, hne1, hne2, ↓reduceDIte, ↓reduceIte, hs]
      have hsub : (strBase + idx) - strBase = idx := by omega
      have hro : ∀ (s1 s2 : List UInt8) (hp0 hp0' : 0 < ba) (hp1 : s1.length + 1 < ptrDiffLimit)
          (hp2 : s2.length + 1 < ptrDiffLimit), s1 = s2 → roStrBlk s1 ba hp0 hp1 = roStrBlk s2 ba hp0' hp2 := by
        intro s1 s2 hp0 hp0' hp1 hp2 heqs; subst heqs; rfl
      exact congrArg some (hro _ _ _ _ _ _ (by simp [hsub, heq]))
    · intro i hi
      simp [roStrBlk, Block.bytes, Array.getD, (by omega : i < bs.length + 1), Array.getElem_ofFn, hi]
    · simp [roStrBlk, Block.bytes, Array.getD, Array.getElem_ofFn]
  · -- `GlobalInitOk`
    refine ⟨List.range ng, List.length_range, List.nodup_range, ?_⟩
    intro i hi
    have hiNg : i < ng := by simpa [List.length_range] using hi
    have hgetR : (List.range ng)[i]'hi = i := List.getElem_range hi
    rw [hgetR]
    change Eval.GlobalObjOk prog globals m (gs[i]'hiNg) i (decide (prog.globals.length ≤ i))
    have hglobSym : globals[(gs[i]'hiNg).sym]? = some (i, (gs[i]'hiNg).ty) := by
      simpa [globals, Nat.zero_add] using globMap_foldr_zipIdx gs hGlobNodup 0 i hiNg
    have hmBlk : m.blocks i = some (mkGBlk i hiNg) := by
      rw [hmBlocks i (by omega)]
      simp only [hiNg, ↓reduceDIte]
    refine ⟨hglobSym, mkGBlk i hiNg, hmBlk, rfl, rfl, rfl, rfl, rfl, (mkGBlk i hiNg).baseAligned, ?_⟩
    simp only [decide_eq_true_eq]
    split
    · rename_i hstd
      have hmemDrop : gs[i]'hiNg ∈ gs.drop prog.globals.length := by
        have hltD : i - prog.globals.length < (gs.drop prog.globals.length).length := by
          simp only [List.length_drop]; omega
        have : gs[i]'hiNg = (gs.drop prog.globals.length)[i - prog.globals.length]'hltD := by
          simp [Nat.add_sub_cancel' hstd]
        rw [this]; exact List.getElem_mem _
      obtain ⟨hgTy, hgInit, hgInitB⟩ := hStdioOk (gs[i]'hiNg) hmemDrop
      refine ⟨.null, .inl rfl, ?_⟩
      have hsz8 : (mkGBlk i hiNg).size = 8 := by
        simp [mkGBlk, globBlk, hgTy, filePtrTy, sizeofTy]
      have halOk : Mem.isAligned (mkGBlk i hiNg) 0 8 = true := by
        simp only [Mem.isAligned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨by decide, by decide⟩, ?_⟩
        have hz : (0 : Int64).toInt.toNat = 0 := rfl
        rw [hz, Nat.add_zero]
        simp only [mkGBlk, globBlk, stride]
        omega
      have hbyte0 : ∀ j, j < 8 → (mkGBlk i hiNg).bytes j = .byte 0 := by
        intro j hj
        have hj' : j < max 1 (sizeofTy prog.tags (gs[i]'hiNg).ty) := by rw [← hsz8] at hj; exact hj
        rw [show mkGBlk i hiNg = globBlk prog.tags (gs[i]'hiNg) _ _ _ _ _ from rfl, globBlk_bytes _ _ _ _ _ _ _ j hj']
        simp [rawGlobalBytes, hgInit, hgInitB]
      have hlist : (List.range 8).map (fun j => (mkGBlk i hiNg).bytes j) =
          List.replicate 8 (.byte 0) := by
        refine List.ext_getElem (by simp) fun j hj1 _ => ?_
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hbyte0 j (by simpa using hj1)
      rw [hgTy]
      unfold Mem.readTyped Mem.readBytes
      simp only [hmBlk, bind, Option.bind, pure, Pure.pure, filePtrTy, CTy.unqual, sizeofTy, alignofTy]
      rw [halOk]
      simp only [Mem.inSubBounds, Mem.fullSubObj, hsz8,
        show (0 : Int64).toInt = 0 from rfl, show (0 : Int).toNat = 0 from rfl, Nat.zero_add, hlist]
      rfl
    · have hok := hGlobOk (gs[i]'hiNg) (List.getElem_mem hiNg)
      simp only [globalEntryOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      cases hgi : (gs[i]'hiNg).init? with
      | some gi =>
        have hokI := hok.2
        simp only [hgi] at hokI
        cases hev : evalPureConstInit prog.tags (gs[i]'hiNg).ty gi with
        | some ubs =>
          simp only [hev, decide_eq_true_eq] at hokI
          refine ⟨ubs.map .byte, evalPureConstInit_sound prog globals m (gs[i]'hiNg).ty gi ubs hev,
            by simpa [mkGBlk, globBlk] using hokI, ?_⟩
          intro j hj
          rw [show mkGBlk i hiNg = globBlk prog.tags (gs[i]'hiNg) _ _ _ _ _ from rfl, globBlk_bytes _ _ _ _ _ _ _ j hj]
          simp [rawGlobalBytes, hgi, hev]
        | none =>
          simp only [hev, decide_eq_true_eq] at hokI
          have hHashEv : evalPureConstMemInit prog.tags (gs[i]'hiNg).ty gi = some Hash.hashFuncsBytes := by
            have htagF : lookupRecord? prog.tags "hash_functions" = some Hash.hashFuncsLayout := by decide +kernel
            have hEvAll : evalPureConstMemBytes prog.tags Curl.Code.All.Lib__hash.tu.globals[2]! = some Hash.hashFuncsBytes := by
              have hgl : Curl.Code.All.Lib__hash.tu.globals[2]! =
                  { sym := ⟨some "hash.c", "hash_functions"⟩, ty := .array (.const_ (.structTy "hash_functions")) 2, isConst := true,
                    init? := some (.cons (.cons (.expr (.addrOfFn ⟨some "hash.c", "hash_str"⟩ (.int .u64) [.ptr (.const_ .void), .int .u64, .int .u64] false))
                        (.cons (.expr (.addrOfFn ⟨some "hash.c", "compare_bytes"⟩ (.int .u64) [.ptr (.const_ .void), .int .u64, .ptr (.const_ .void), .int .u64] false)) .nil))
                      (.cons (.cons (.expr (.addrOfFn ⟨some "hash.c", "hash_socket"⟩ (.int .u64) [.ptr (.const_ .void), .int .u64, .int .u64] false))
                        (.cons (.expr (.addrOfFn ⟨some "hash.c", "compare_socket"⟩ (.int .u64) [.ptr (.const_ .void), .int .u64, .ptr (.const_ .void), .int .u64] false)) .nil)) .nil)) } := rfl
              rw [hgl]; simp only [evalPureConstMemBytes, evalPureConstMemInit, evalPureArrayMemInit, evalPureStructMemInit, htagF,
                Hash.hashFuncsLayout, CTy.unqual, Eval.spliceBytes, Eval.evalCast, Mem.encodeVal, bind, Option.bind, Pure.pure,
                Hash.hashFuncsBytes, Hash.hashFnTy, Hash.compFnTy]; rfl
            rw [hokI] at hgi ⊢
            simp only [evalPureConstMemBytes, hgi] at hEvAll
            exact hEvAll
          have hlenH : Hash.hashFuncsBytes.length ≤ (mkGBlk i hiNg).size := by
            change Hash.hashFuncsBytes.length ≤ max 1 (sizeofTy prog.tags (gs[i]'hiNg).ty)
            rw [hokI, Hash.hashFuncsBytes_len]; decide +kernel
          refine ⟨Hash.hashFuncsBytes, evalPureConstMemInit_sound prog globals m (gs[i]'hiNg).ty gi Hash.hashFuncsBytes hHashEv, hlenH, ?_⟩
          intro j hj
          rw [show mkGBlk i hiNg = globBlk prog.tags (gs[i]'hiNg) _ _ _ _ _ from rfl, globBlk_bytes _ _ _ _ _ _ _ j hj]
          simp [rawGlobalBytes, hgi, hev, hHashEv]
      | none =>
        cases hib : (gs[i]'hiNg).initBytes? with
        | none =>
          intro j hj
          rw [show mkGBlk i hiNg = globBlk prog.tags (gs[i]'hiNg) _ _ _ _ _ from rfl, globBlk_bytes _ _ _ _ _ _ _ j hj]
          simp [rawGlobalBytes, hgi, hib]
        | some ubs =>
          intro j hj
          rw [show mkGBlk i hiNg = globBlk prog.tags (gs[i]'hiNg) _ _ _ _ _ from rfl, globBlk_bytes _ _ _ _ _ _ _ j hj]
          simp only [rawGlobalBytes, hgi, hib, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases ubs[j]? <;> rfl
  · -- `ErrnoInitOk`
    have hmErrno : m.blocks (ng + 2) = some errnoB := by
      rw [hmBlocks (ng + 2) (by omega)]
      simp only [show ¬(ng + 2 < ng) by omega, show ¬(ng + 2 = ng) by omega,
        show ¬(ng + 2 = ng + 1) by omega, ↓reduceDIte, ↓reduceIte]
    refine ⟨?_, errnoB, hmErrno, rfl, rfl, rfl, rfl, rfl, errnoB.baseAligned, ?_⟩
    · intro sym b ty hget
      have hlt : (b : Nat) < ng := by simpa [ng] using globMap_foldr_zipIdx_lt gs 0 sym b ty hget
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right ng 2))
    · intro i hi
      simp [errnoB, errnoBlkDef, Block.bytes, Array.getD, hi, Array.getElem_ofFn]
  · -- `ValHasCTy`
    intro ty v hm
    simp only [args, Curl.Code.mainContract, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> trivial
  · -- `interpSpecProp m args none (argc >= 0 && posix_argv(argc, argv))`
    have hblkArr : m.blocks ng = some argvArrB := by
      rw [hmBlocks ng (by omega)]
      simp only [show ¬(ng < ng) by omega, ↓reduceDIte, ↓reduceIte]
    have hblk0 : m.blocks (ng + 1) = some argv0B := by
      rw [hmBlocks (ng + 1) (by omega)]
      simp only [show ¬(ng + 1 < ng) by omega, show ¬(ng + 1 = ng) by omega, ↓reduceDIte, ↓reduceIte]
    refine ⟨⟨1, 0, rfl, rfl, by omega⟩, ?_⟩
    refine ⟨1, ng, 0, ⟨0, 16, by decide⟩, argvArrB, rfl, by omega, rfl, hblkArr, rfl, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨Mem.encodePtr (ng + 1) 0 ⟨0, 5, by decide⟩, ng + 1, 0, ⟨0, 5, by decide⟩, 4, argv0B, ?_, ?_, hblk0, rfl, ?_⟩
      · unfold Mem.readBytes
        simp [hblkArr, Mem.inSubBounds, argvArrB, argvArrayBlk, Block.bytes, Array.getD, Array.getElem_ofFn, Mem.encodePtr]
        rfl
      · rfl
      · unfold Mem.strlenAt
        simp [hblk0, argv0B, argv0Blk, argv0Bytes, Mem.strlenAt.go, Block.bytes, Array.getD, Array.getElem_ofFn]
        decide
    · refine ⟨Mem.encodeNull, ?_, rfl⟩
      unfold Mem.readBytes
      simp [hblkArr, Mem.inSubBounds, argvArrB, argvArrayBlk, Block.bytes, Array.getD, Array.getElem_ofFn, Mem.encodeNull]
      rfl

end Curl.NonVacuity
