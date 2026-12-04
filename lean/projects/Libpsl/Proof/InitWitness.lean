import Libpsl.Proof.Init
import Libpsl.Proof.InitBuiltin
import C99.Proof.Mem

/-!
# Initialization Write Lemmas

The concrete x86-64 address assignment and byte-count lemmas here support a nonvacuity proof for
the full `-Druntime=no` translation unit set. These lemmas do not by themselves establish that
`initProg Libpsl.allFiles` succeeds.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem

private def witnessGlobalEntries (tu : TU) : List (Linkage × VarDecl) :=
  tuOwnGlobals tu.items

private theorem witnessLibcGlobals : witnessGlobalEntries Libpsl.Psl.libcABI = [] := by
  simp [witnessGlobalEntries, tuOwnGlobals, Libpsl.Psl.libcABI]

private theorem witnessLookupGlobals : witnessGlobalEntries Libpsl.Lookup.lookupTU =
    [(.static_, Libpsl.Lookup.lookupTU_global_multibyte_length_table)] := rfl

private theorem witnessPslGlobals : witnessGlobalEntries Libpsl.Psl.pslTU =
    [(.static_, Libpsl.Psl.pslTU_global_kDafsa),
     (.static_, Libpsl.Psl.pslTU_global__psl_file_time),
     (.static_, Libpsl.Psl.pslTU_global__psl_nsuffixes),
     (.static_, Libpsl.Psl.pslTU_global__psl_nexceptions),
     (.static_, Libpsl.Psl.pslTU_global__psl_nwildcards),
     (.static_, Libpsl.Psl.pslTU_global__psl_sha1_checksum),
     (.static_, Libpsl.Psl.pslTU_global__psl_filename),
     (.static_, Libpsl.Psl.pslTU_global_builtin_psl),
     (.static_, Libpsl.Psl.pslTU_global__psl_dist_filename),
     (.static_, Libpsl.Psl.pslTU_global_maxint)] := rfl

private theorem witnessLinkedGlobals : (progOfTUs Libpsl.allFiles).globals =
    [(.static_, Libpsl.Lookup.lookupTU_global_multibyte_length_table)] ++
      witnessGlobalEntries Libpsl.Psl.pslTU := by
  simp only [progOfTUs, allFiles_noFunctionAliases]
  change witnessGlobalEntries Libpsl.Psl.libcABI ++ (witnessGlobalEntries Libpsl.Lookup.lookupTU ++
    (witnessGlobalEntries Libpsl.Psl.pslTU ++ [])) = _
  rw [witnessLibcGlobals, List.nil_append, witnessLookupGlobals, List.append_nil]

/-- Separated, aligned x86-64 address ranges for the globals, function statics and string
storage allocated during initialization. -/
def witnessGlobBase (i : Nat) : UInt64 := UInt64.ofNat (0x100000 + i * 0x10000)

def witnessStaticBase (i : Nat) : UInt64 := UInt64.ofNat (0x500000 + i * 0x10000)

def witnessStrBase (i : Nat) : UInt64 := UInt64.ofNat (0x900000 + i * 0x10000)

def witnessErrnoBase : UInt64 := UInt64.ofNat 0xD00000

/-- Writing a `u8` integer sequence succeeds whenever the existing writable block holds its
bytes. This depends only on the sequence length, not on its contents. -/
theorem writeInitVal_u8Seq_some {prog : Prog} {env : Env} {m : Mem} {b : BlockId}
    {blk : Block} {vals : Array Int} {strBase : Nat → UInt64} {ns : Nat}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) (hsize : vals.size ≤ blk.size) :
    ∃ m', writeInitVal prog env m strBase b 0
      (.array (.const_ (.int .u8)) (some vals.size)) (.intSeq .dec vals) ns = some (m', ns) := by
  have hsum : (vals.toList.map (fun _ : Int => 1)).sum = vals.toList.length := by
    induction vals.toList with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at *; omega
  have hlen : (vals.toList.flatMap (fun v =>
      Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v))).length = vals.size := by
    simp only [List.length_flatMap, C99.Proof.encodeInt_length]
    simp only [IntKind.bytes, IntKind.bits]
    change (vals.toList.map (fun _ : Int => 1)).sum = vals.size
    rw [hsum]
    simp
  have hin : Mem.inBounds blk 0 (vals.toList.flatMap (fun v =>
      Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v))).length = true := by
    simp [Mem.inBounds, hlen, hsize]
  obtain ⟨m', hw⟩ := C99.Proof.writeBytes_eq_some hb hrw hin
  refine ⟨m', ?_⟩
  unfold writeInitVal
  simp only [CTy.unqual, CTy.arrayLeafIntKind?]
  simp [hw]

/-- Writing a `i8` integer sequence succeeds whenever the existing writable block holds its
bytes. This depends only on the sequence length, not on its contents. -/
theorem writeInitVal_i8Seq_some {prog : Prog} {env : Env} {m : Mem} {b : BlockId}
    {blk : Block} {vals : Array Int} {strBase : Nat → UInt64} {ns : Nat}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) (hsize : vals.size ≤ blk.size) :
    ∃ m', writeInitVal prog env m strBase b 0
      (.array (.const_ (.int .i8)) (some vals.size)) (.intSeq .dec vals) ns = some (m', ns) := by
  have hsum : (vals.toList.map (fun _ : Int => 1)).sum = vals.toList.length := by
    induction vals.toList with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at *; omega
  have hlen : (vals.toList.flatMap (fun v =>
      Mem.encodeInt .i8 (BitVec.ofInt IntKind.i8.bits v))).length = vals.size := by
    simp only [List.length_flatMap, C99.Proof.encodeInt_length]
    simp only [IntKind.bytes, IntKind.bits]
    change (vals.toList.map (fun _ : Int => 1)).sum = vals.size
    rw [hsum]
    simp
  have hin : Mem.inBounds blk 0 (vals.toList.flatMap (fun v =>
      Mem.encodeInt .i8 (BitVec.ofInt IntKind.i8.bits v))).length = true := by
    simp [Mem.inBounds, hlen, hsize]
  obtain ⟨m', hw⟩ := C99.Proof.writeBytes_eq_some hb hrw hin
  refine ⟨m', ?_⟩
  unfold writeInitVal
  simp only [CTy.unqual, CTy.arrayLeafIntKind?]
  simp [hw]

/-- Writing a string-array initializer succeeds when its bytes fit the writable block. -/
theorem writeInitVal_str_some {prog : Prog} {env : Env} {m : Mem} {b : BlockId}
    {blk : Block} {s : String} {el : CTy} {strBase : Nat → UInt64} {ns : Nat}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hsize : s.utf8ByteSize + 1 ≤ blk.size) :
    ∃ m', writeInitVal prog env m strBase b 0
      (.array el (some (s.utf8ByteSize + 1))) (.expr (.strLit s)) ns = some (m', ns) := by
  have hlen : ((List.range s.utf8ByteSize).map
      (fun i => MemByte.byte ((s.toByteArray[i]?).getD 0)) ++ [MemByte.byte 0]).length =
      s.utf8ByteSize + 1 := by simp
  have hin : Mem.inBounds blk 0
      ((List.range s.utf8ByteSize).map
        (fun i => MemByte.byte ((s.toByteArray[i]?).getD 0)) ++ [MemByte.byte 0]).length = true := by
    simp [Mem.inBounds, hlen, hsize]
  obtain ⟨m', hw⟩ := C99.Proof.writeBytes_eq_some hb hrw hin
  refine ⟨m', ?_⟩
  unfold writeInitVal
  simp [CTy.unqual, hw]

/-- If every declaration in a global list can be allocated and initialized for every
incoming state, the global-initialization control loop succeeds. This proof unfolds only the
loop control; each payload is discharged by the supplied initializer result. -/
theorem initGlobs_isSome_of_allocVarInit {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env : Env} {m : Mem} {items : List (Linkage × VarDecl)}
    (halloc : ∀ i n e mm, ∀ item ∈ items,
      (allocVarInit prog e mm base strBase i n item.2).isSome = true) :
    (initProg.initGlobs base strBase prog idx ns env m items).isSome = true := by
  induction items generalizing idx ns env m with
  | nil => simp [initProg.initGlobs]
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      unfold initProg.initGlobs
      split
      · next hbound =>
          apply ih
          intro i n e mm item hmem
          exact halloc i n e mm item (by simp [hmem])
      · next hnot =>
          simp only [bind, Option.bind]
          have hsuccess := halloc idx ns (bindTUScope env env (prog.globalFnScope d.name)) m (link, d) (.head _)
          cases hallocHead : allocVarInit prog (bindTUScope env env (prog.globalFnScope d.name)) m base strBase idx ns d with
          | none => simp [hallocHead] at hsuccess
          | some a =>
              rcases a with ⟨bid, ty, m1, ns1⟩
              apply ih
              intro i n e mm item hmem
              exact halloc i n e mm item (by simp [hmem])

open Lean Meta Elab Tactic in
local elab "unfold_lhs" h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, rhs) := decl.type.eq? | throwError "expected equality"
  let some lhs' ← unfoldDefinition? lhs | throwError "cannot unfold"
  let newType ← mkEq lhs' rhs
  let goal ← getMainGoal
  let newGoal ← goal.assert decl.userName newType (mkFVar decl.fvarId)
  let (_, newGoal) ← newGoal.intro1P
  let newGoal ← newGoal.tryClear decl.fvarId
  replaceMainGoal [newGoal]

/-- Allocating and initializing a writable `u8` sequence declaration succeeds for any incoming
memory, provided its array length is nonzero and within the machine allocation bound. -/
theorem allocVarInit_u8Seq_isSome {prog : Prog} {env : Env} {m : Mem}
    {base strBase : Nat → UInt64} {idx ns : Nat} {name : String} {vals : Array Int}
    (hbase : (base idx).toNat % 1 = 0) (hpos : 0 < vals.size)
    (hbound : vals.size < ptrDiffLimit) :
    (allocVarInit prog env m base strBase idx ns
      { name := name, ty := .array (.const_ (.int .u8)) (some vals.size),
        init? := some (.intSeq .dec vals) }).isSome = true := by
  have hnotnone : allocVarInit prog env m base strBase idx ns
      { name := name, ty := .array (.const_ (.int .u8)) (some vals.size),
        init? := some (.intSeq .dec vals) } ≠ none := by
    intro h
    unfold_lhs h
    dsimp [resolveDeclTy, CTy.isReadOnly] at h
    simp only [Option.bind] at h
    split at h
    · next halloc =>
        unfold_lhs halloc
        simp [sizeofTy, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, hbase] at halloc
        omega
    · next a halloc =>
        rcases a with ⟨bid, m1⟩
        unfold_lhs halloc
        simp [sizeofTy, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, hbase] at halloc
        rcases halloc with ⟨hallocSize⟩
        rename_i hallocEq
        have hpair : m.alloc (max 1 vals.size) 1 .rw .global (base idx)
            (fun _ => .byte 0) hallocSize (by decide) (by simpa using hbase) = (bid, m1) := by
          exact hallocEq
        let blk : Block := ⟨max 1 vals.size, 1, .rw, .global, base idx, fun _ => .byte 0,
          hallocSize, by decide, by simpa using hbase⟩
        have hblkAlloc : (m.alloc (max 1 vals.size) 1 .rw .global (base idx)
            (fun _ => .byte 0) hallocSize (by decide) (by simpa using hbase)).2.blocks
            m.nextBlock = some blk :=
          C99.Proof.alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
        have hmem : m1 = (m.alloc (max 1 vals.size) 1 .rw .global (base idx)
            (fun _ => .byte 0) hallocSize (by decide) (by simpa using hbase)).2 :=
          (congrArg Prod.snd hpair).symm
        have hbid : m.nextBlock = bid := congrArg Prod.fst hpair
        have hblk : m1.blocks bid = some blk := by
          rw [hmem, ← hbid]
          exact hblkAlloc
        have hwrite := writeInitVal_u8Seq_some (prog := prog) (env := env)
          (m := m1) (b := bid) (blk := blk) (vals := vals) (strBase := strBase) (ns := ns)
          hblk (by rfl) (Nat.le_max_right _ _)
        obtain ⟨mW, hw⟩ := hwrite
        simp [hw] at h
  cases hres : allocVarInit prog env m base strBase idx ns
      { name := name, ty := .array (.const_ (.int .u8)) (some vals.size),
        init? := some (.intSeq .dec vals) } with
  | none => exact (hnotnone hres).elim
  | some _ => rfl

/-- Allocating and initializing a writable `i8` sequence declaration succeeds for any incoming
memory, provided its array length is nonzero and within the machine allocation bound. -/
theorem allocVarInit_i8Seq_isSome {prog : Prog} {env : Env} {m : Mem}
    {base strBase : Nat → UInt64} {idx ns : Nat} {name : String} {vals : Array Int}
    (hbase : (base idx).toNat % 1 = 0) (hpos : 0 < vals.size)
    (hbound : vals.size < ptrDiffLimit) :
    (allocVarInit prog env m base strBase idx ns
      { name := name, ty := .array (.const_ (.int .i8)) (some vals.size),
        init? := some (.intSeq .dec vals) }).isSome = true := by
  have hnotnone : allocVarInit prog env m base strBase idx ns
      { name := name, ty := .array (.const_ (.int .i8)) (some vals.size),
        init? := some (.intSeq .dec vals) } ≠ none := by
    intro h
    unfold_lhs h
    dsimp [resolveDeclTy, CTy.isReadOnly] at h
    simp only [Option.bind] at h
    split at h
    · next halloc =>
        unfold_lhs halloc
        simp [sizeofTy, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, hbase] at halloc
        omega
    · next a halloc =>
        rcases a with ⟨bid, m1⟩
        unfold_lhs halloc
        simp [sizeofTy, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, hbase] at halloc
        rcases halloc with ⟨hallocSize⟩
        rename_i hallocEq
        have hpair : m.alloc (max 1 vals.size) 1 .rw .global (base idx)
            (fun _ => .byte 0) hallocSize (by decide) (by simpa using hbase) = (bid, m1) := by
          exact hallocEq
        let blk : Block := ⟨max 1 vals.size, 1, .rw, .global, base idx, fun _ => .byte 0,
          hallocSize, by decide, by simpa using hbase⟩
        have hblkAlloc : (m.alloc (max 1 vals.size) 1 .rw .global (base idx)
            (fun _ => .byte 0) hallocSize (by decide) (by simpa using hbase)).2.blocks
            m.nextBlock = some blk :=
          C99.Proof.alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
        have hmem : m1 = (m.alloc (max 1 vals.size) 1 .rw .global (base idx)
            (fun _ => .byte 0) hallocSize (by decide) (by simpa using hbase)).2 :=
          (congrArg Prod.snd hpair).symm
        have hbid : m.nextBlock = bid := congrArg Prod.fst hpair
        have hblk : m1.blocks bid = some blk := by
          rw [hmem, ← hbid]
          exact hblkAlloc
        have hwrite := writeInitVal_i8Seq_some (prog := prog) (env := env)
          (m := m1) (b := bid) (blk := blk) (vals := vals) (strBase := strBase) (ns := ns)
          hblk (by rfl) (Nat.le_max_right _ _)
        obtain ⟨mW, hw⟩ := hwrite
        simp [hw] at h
  cases hres : allocVarInit prog env m base strBase idx ns
      { name := name, ty := .array (.const_ (.int .i8)) (some vals.size),
        init? := some (.intSeq .dec vals) } with
  | none => exact (hnotnone hres).elim
  | some _ => rfl

/-- Integer writes accept a value of any integer source kind; encoding uses the destination kind. -/
theorem writeVal_int_any_source_some {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    {ty : CTy} {k : IntKind} {v : Val} {iv : Int}
    (hnc : ty.isConst = false) (hk : ty.unqual = .int k)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hal : Mem.isAligned blk off k.align = true)
    (hin : Mem.inBounds blk off k.bytes = true)
    (hvi : ∃ src, valAsInt? v = some (src, iv)) :
    ∃ m', Sem.writeVal m b off ty v = some m' := by
  have hin2 : Mem.inBounds blk off (Mem.encodeInt k (BitVec.ofInt k.bits iv)).length = true := by
    simpa [C99.Proof.encodeInt_length] using hin
  obtain ⟨m', hm'⟩ := C99.Proof.writeBytes_eq_some hb hrw hin2
  rcases hvi with ⟨src, hvi⟩
  refine ⟨m', ?_⟩
  unfold Sem.writeVal
  simp [hnc, hb, hk, CTy.unqual, CTy.intKind?, hal, hvi, hm', bind, Option.bind]

/-- Initializing a 64-bit scalar literal succeeds at any four-byte-aligned base. -/
theorem allocVarInit_i64Lit_isSome {prog : Prog} {env : Env} {m : Mem}
    {base strBase : Nat → UInt64} {idx ns : Nat} {name : String} {v : Int}
    (hbase : (base idx).toNat % 8 = 0)
    (hbound : 8 < ptrDiffLimit) :
    (allocVarInit prog env m base strBase idx ns
      { name := name, ty := .int .i64, init? := some (.expr (.lit v)) }).isSome = true := by
  have hnotnone : allocVarInit prog env m base strBase idx ns
      { name := name, ty := .int .i64, init? := some (.expr (.lit v)) } ≠ none := by
    intro h
    unfold_lhs h
    dsimp [resolveDeclTy, CTy.isReadOnly] at h
    simp only [Option.bind] at h
    split at h
    · next halloc =>
        unfold_lhs halloc
        simp [sizeofTy, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, hbase] at halloc
        omega
    · next a halloc =>
        rcases a with ⟨bid, m1⟩
        unfold_lhs halloc
        simp [sizeofTy, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, hbase] at halloc
        rcases halloc with ⟨hallocSize⟩
        rename_i hallocEq
        have hpair : m.alloc 8 8 .rw .global (base idx) (fun _ => .byte 0)
            hallocSize (by decide) hbase = (bid, m1) := by exact hallocEq
        let blk : Block := ⟨8, 8, .rw, .global, base idx, (fun _ => .byte 0),
          hallocSize, by decide, hbase⟩
        have hblkAlloc : (m.alloc 8 8 .rw .global (base idx) (fun _ => .byte 0)
            hallocSize (by decide) hbase).2.blocks m.nextBlock = some blk :=
          C99.Proof.alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
        have hmem : m1 = (m.alloc 8 8 .rw .global (base idx) (fun _ => .byte 0)
            hallocSize (by decide) hbase).2 := (congrArg Prod.snd hpair).symm
        have hbid : m.nextBlock = bid := congrArg Prod.fst hpair
        have hblk : m1.blocks bid = some blk := by rw [hmem, ← hbid]; exact hblkAlloc
        have hmod : (base idx).toNat % IntKind.i64.bytes = 0 := by
          simpa [IntKind.bytes, IntKind.bits] using hbase
        have halw : Mem.isAligned blk 0 IntKind.i64.align = true := by
          simpa [Mem.isAligned, Int64.toInt, IntKind.align, IntKind.bytes] using
            (And.intro (by decide : 0 < IntKind.i64.bytes) hmod)
        have hin : Mem.inBounds blk 0 IntKind.i64.bytes = true := by
          simp [Mem.inBounds, Int64.toInt, IntKind.bytes, IntKind.bits, blk]
        let iv := if IntKind.i32.signed then (BitVec.ofInt IntKind.i32.bits v).toInt
          else ((BitVec.ofInt IntKind.i32.bits v).toNat : Int)
        obtain ⟨mW, hw⟩ := writeVal_int_any_source_some (m := m1) (b := bid)
          (off := 0) (blk := blk) (ty := .int .i64) (k := .i64)
          (v := ofIntCast .i32 v) (iv := iv)
          (by rfl) (by rfl) hblk (by rfl) halw hin (by simp [valAsInt?, ofIntCast, iv])
        have hw' : writeVal m1 bid 0 (CTy.int .i64).stripConst (ofIntCast .i32 v) = some mW := hw
        simp only [C99.Sem.writeInitVal, C99.Sem.evalConstExpr, bind, Option.bind] at h
        rw [hw'] at h
        simp at h
  cases hres : allocVarInit prog env m base strBase idx ns
      { name := name, ty := .int .i64, init? := some (.expr (.lit v)) } with
  | none => exact (hnotnone hres).elim
  | some _ => rfl

/-- Allocating and initializing a string-array declaration succeeds when its UTF-8 bytes fit the
declared array and the base is aligned. -/
theorem allocVarInit_str_isSome {prog : Prog} {env : Env} {m : Mem}
    {base strBase : Nat → UInt64} {idx ns : Nat} {name : String} {s : String}
    (hbase : (base idx).toNat % 1 = 0)
    (hbound : s.utf8ByteSize + 1 < ptrDiffLimit) :
    (allocVarInit prog env m base strBase idx ns
      { name := name, ty := .array (.const_ (.int .i8)) (some (s.utf8ByteSize + 1)),
        init? := some (.expr (.strLit s)) }).isSome = true := by
  have hnotnone : allocVarInit prog env m base strBase idx ns
      { name := name, ty := .array (.const_ (.int .i8)) (some (s.utf8ByteSize + 1)),
        init? := some (.expr (.strLit s)) } ≠ none := by
    intro h
    unfold_lhs h
    dsimp [resolveDeclTy, CTy.isReadOnly] at h
    simp only [Option.bind] at h
    split at h
    · next halloc =>
        unfold_lhs halloc
        simp [sizeofTy, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, hbase] at halloc
        omega
    · next a halloc =>
        rcases a with ⟨bid, m1⟩
        unfold_lhs halloc
        simp [sizeofTy, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, hbase] at halloc
        rcases halloc with ⟨hallocSize⟩
        rename_i hallocEq
        have hpair : m.alloc (s.utf8ByteSize + 1) 1 .rw .global (base idx)
            (fun _ => .byte 0) hallocSize (by decide) (by simpa using hbase) = (bid, m1) := by
          exact hallocEq
        let blk : Block := ⟨s.utf8ByteSize + 1, 1, .rw, .global, base idx, fun _ => .byte 0,
          hallocSize, by decide, by simpa using hbase⟩
        have hblkAlloc : (m.alloc (s.utf8ByteSize + 1) 1 .rw .global (base idx)
            (fun _ => .byte 0) hallocSize (by decide) (by simpa using hbase)).2.blocks
            m.nextBlock = some blk :=
          C99.Proof.alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
        have hmem : m1 = (m.alloc (s.utf8ByteSize + 1) 1 .rw .global (base idx)
            (fun _ => .byte 0) hallocSize (by decide) (by simpa using hbase)).2 :=
          (congrArg Prod.snd hpair).symm
        have hbid : m.nextBlock = bid := congrArg Prod.fst hpair
        have hblk : m1.blocks bid = some blk := by
          rw [hmem, ← hbid]
          exact hblkAlloc
        have hwrite := writeInitVal_str_some (prog := prog) (env := env)
          (m := m1) (b := bid) (blk := blk) (s := s) (el := .const_ (.int .i8))
          (strBase := strBase) (ns := ns) hblk (by rfl) (Nat.le_refl _)
        obtain ⟨mW, hw⟩ := hwrite
        simp [hw] at h
  cases hres : allocVarInit prog env m base strBase idx ns
      { name := name, ty := .array (.const_ (.int .i8)) (some (s.utf8ByteSize + 1)),
        init? := some (.expr (.strLit s)) } with
  | none => exact (hnotnone hres).elim
  | some _ => rfl

/-- Initializing a 32-bit scalar literal succeeds at any four-byte-aligned base. -/
theorem allocVarInit_i32Lit_isSome {prog : Prog} {env : Env} {m : Mem}
    {base strBase : Nat → UInt64} {idx ns : Nat} {name : String} {v : Int}
    (hbase : (base idx).toNat % 4 = 0)
    (hbound : 4 < ptrDiffLimit) :
    (allocVarInit prog env m base strBase idx ns
      { name := name, ty := .int .i32, init? := some (.expr (.lit v .i32)) }).isSome = true := by
  have hnotnone : allocVarInit prog env m base strBase idx ns
      { name := name, ty := .int .i32, init? := some (.expr (.lit v .i32)) } ≠ none := by
    intro h
    unfold_lhs h
    dsimp [resolveDeclTy, CTy.isReadOnly] at h
    simp only [Option.bind] at h
    split at h
    · next halloc =>
        unfold_lhs halloc
        simp [sizeofTy, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, hbase] at halloc
        omega
    · next a halloc =>
        rcases a with ⟨bid, m1⟩
        unfold_lhs halloc
        simp [sizeofTy, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits, hbase] at halloc
        rcases halloc with ⟨hallocSize⟩
        rename_i hallocEq
        have hpair : m.alloc 4 4 .rw .global (base idx) (fun _ => .byte 0)
            hallocSize (by decide) hbase = (bid, m1) := by exact hallocEq
        let blk : Block := ⟨4, 4, .rw, .global, base idx, (fun _ => .byte 0),
          hallocSize, by decide, hbase⟩
        have hblkAlloc : (m.alloc 4 4 .rw .global (base idx) (fun _ => .byte 0)
            hallocSize (by decide) hbase).2.blocks m.nextBlock = some blk :=
          C99.Proof.alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
        have hmem : m1 = (m.alloc 4 4 .rw .global (base idx) (fun _ => .byte 0)
            hallocSize (by decide) hbase).2 := (congrArg Prod.snd hpair).symm
        have hbid : m.nextBlock = bid := congrArg Prod.fst hpair
        have hblk : m1.blocks bid = some blk := by rw [hmem, ← hbid]; exact hblkAlloc
        have hmod : (base idx).toNat % IntKind.i32.bytes = 0 := by
          simpa [IntKind.bytes, IntKind.bits] using hbase
        have halw : Mem.isAligned blk 0 IntKind.i32.align = true := by
          simpa [Mem.isAligned, Int64.toInt, IntKind.align, IntKind.bytes] using
            (And.intro (by decide : 0 < IntKind.i32.bytes) hmod)
        have hin : Mem.inBounds blk 0 IntKind.i32.bytes = true := by
          simp [Mem.inBounds, Int64.toInt, IntKind.bytes, IntKind.bits, blk]
        obtain ⟨mW, hw⟩ := C99.Proof.writeVal_int_some (m := m1) (b := bid)
          (off := 0) (blk := blk) (ty := .int .i32) (k := .i32)
          (v := ofIntCast .i32 v)
          (iv := if IntKind.i32.signed then (BitVec.ofInt IntKind.i32.bits v).toInt
            else ((BitVec.ofInt IntKind.i32.bits v).toNat : Int))
          (by rfl) (by rfl) hblk (by rfl) halw hin (by simp [valAsInt?, ofIntCast])
        have hw' : writeVal m1 bid 0 (CTy.int .i32).stripConst (ofIntCast .i32 v) = some mW := hw
        simp only [C99.Sem.writeInitVal, C99.Sem.evalConstExpr, bind, Option.bind] at h
        rw [hw'] at h
        simp at h
  cases hres : allocVarInit prog env m base strBase idx ns
      { name := name, ty := .int .i32, init? := some (.expr (.lit v .i32)) } with
  | none => exact (hnotnone hres).elim
  | some _ => rfl

/-- The three pinned count globals are i32 literals and therefore initialize successfully. -/
theorem witness_nsuffixes_allocVarInit {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Psl.pslTU_global__psl_nsuffixes).isSome = true := by
  have hb : (witnessGlobBase idx).toNat % 4 = 0 := by simp [witnessGlobBase]; omega
  have hs : 4 < ptrDiffLimit := by decide
  simpa [Libpsl.Psl.pslTU_global__psl_nsuffixes] using
    (allocVarInit_i32Lit_isSome (prog := progOfTUs Libpsl.allFiles) (env := env) (m := m)
      (base := witnessGlobBase) (strBase := witnessStrBase) (idx := idx) (ns := ns)
      (name := "_psl_nsuffixes") (v := 10231) hb hs)

theorem witness_nexceptions_allocVarInit {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Psl.pslTU_global__psl_nexceptions).isSome = true := by
  have hb : (witnessGlobBase idx).toNat % 4 = 0 := by simp [witnessGlobBase]; omega
  have hs : 4 < ptrDiffLimit := by decide
  simpa [Libpsl.Psl.pslTU_global__psl_nexceptions] using
    (allocVarInit_i32Lit_isSome (prog := progOfTUs Libpsl.allFiles) (env := env) (m := m)
      (base := witnessGlobBase) (strBase := witnessStrBase) (idx := idx) (ns := ns)
      (name := "_psl_nexceptions") (v := 8) hb hs)

theorem witness_nwildcards_allocVarInit {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Psl.pslTU_global__psl_nwildcards).isSome = true := by
  have hb : (witnessGlobBase idx).toNat % 4 = 0 := by simp [witnessGlobBase]; omega
  have hs : 4 < ptrDiffLimit := by decide
  simpa [Libpsl.Psl.pslTU_global__psl_nwildcards] using
    (allocVarInit_i32Lit_isSome (prog := progOfTUs Libpsl.allFiles) (env := env) (m := m)
      (base := witnessGlobBase) (strBase := witnessStrBase) (idx := idx) (ns := ns)
      (name := "_psl_nwildcards") (v := 281) hb hs)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The source array initializer for the multibyte length table. -/
def witnessTableVals : Array Int :=
  match Libpsl.Lookup.lookupTU_global_multibyte_length_table.init? with
  | some (.intSeq _ vals) => vals
  | _ => #[]

theorem witnessTableVals_size : witnessTableVals.size = 16 := rfl

theorem witness_table_allocVarInit {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Lookup.lookupTU_global_multibyte_length_table).isSome = true := by
  have hpos : 0 < witnessTableVals.size := by rw [witnessTableVals_size]; omega
  have hbound : witnessTableVals.size < ptrDiffLimit := by
    rw [witnessTableVals_size]
    decide
  have hbase : (witnessGlobBase idx).toNat % 1 = 0 := by simp [witnessGlobBase]; omega
  simpa [Libpsl.Lookup.lookupTU_global_multibyte_length_table, witnessTableVals,
    Libpsl.Lookup.lookupTU_vals_multibyte_length_table] using
    (allocVarInit_i8Seq_isSome (prog := progOfTUs Libpsl.allFiles) (env := env) (m := m)
      (base := witnessGlobBase) (strBase := witnessStrBase) (idx := idx) (ns := ns)
      (name := "multibyte_length_table") (vals := witnessTableVals) hbase hpos hbound)

/-- The source array initializer of the pinned DAFSA object. -/
def witnessDafsaVals : Array Int :=
  match Libpsl.Psl.pslTU_global_kDafsa.init? with
  | some (.intSeq _ vals) => vals
  | _ => #[]

theorem witnessDafsaVals_size : witnessDafsaVals.size = 56267 := rfl

/-- The actual DAFSA declaration initializes successfully without reducing its payload bytes. -/
theorem witness_kDafsa_allocVarInit {env : Env} {m : Mem} {idx ns : Nat}
    (hbase : (witnessGlobBase idx).toNat % 1 = 0) :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Psl.pslTU_global_kDafsa).isSome = true := by
  have hpos : 0 < witnessDafsaVals.size := by rw [witnessDafsaVals_size]; omega
  have hbound : witnessDafsaVals.size < ptrDiffLimit := by
    rw [witnessDafsaVals_size]
    decide
  apply allocVarInit_u8Seq_isSome (vals := witnessDafsaVals) hbase hpos hbound

/-- A `time_t`-shaped i64 declaration accepts its pinned default-kind literal. -/
theorem allocVarInit_timeT_i64Lit_isSome {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      { name := "_psl_file_time",
        ty := .typedef "time_t" (.typedef "__time_t" (.int .i64)),
        init? := some (.expr (.lit 1784989194)) }).isSome = true := by
  let ty : CTy := .typedef "time_t" (.typedef "__time_t" (.int .i64))
  let d : VarDecl := { name := "_psl_file_time", ty := ty, init? := some (.expr (.lit 1784989194)) }
  let sz := max 1 (sizeofTy (progOfTUs Libpsl.allFiles).tags ty)
  let al := max 1 (alignofTy (progOfTUs Libpsl.allFiles).tags ty)
  have hsz : sz = 8 := by simp [sz, ty, sizeofTy, IntKind.bytes, IntKind.bits]
  have hal : al = 8 := by simp [al, ty, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits]
  have hbase : (witnessGlobBase idx).toNat % 8 = 0 := by simp [witnessGlobBase]; omega
  have hbound : 8 < ptrDiffLimit := by decide
  have hnotnone : allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns d ≠ none := by
    intro h
    unfold C99.Sem.allocVarInit at h
    dsimp only [d, ty, resolveDeclTy, CTy.isReadOnly, bind, Option.bind] at h
    cases hallocOrig : allocChecked m sz al .rw .global (witnessGlobBase idx) (fun _ => .byte 0) with
    | none =>
        have halloc := hallocOrig
        unfold allocChecked at halloc
        simp [sz, al, hsz, hal, hbase, hbound] at halloc
    | some a =>
        rcases a with ⟨bid, m1⟩
        have hpair : m.alloc 8 8 .rw .global (witnessGlobBase idx) (fun _ => .byte 0)
            hbound (by decide) hbase = (bid, m1) := by
          simpa [allocChecked, sz, al, hsz, hal, hbase, hbound] using hallocOrig
        have hallocInH : allocChecked m sz al .rw .global (witnessGlobBase idx)
            (fun _ => .byte 0) = some (bid, m1) := hallocOrig
        have hallocExpanded : allocChecked m
            (max 1 (sizeofTy (progOfTUs Libpsl.allFiles).tags ty))
            (max 1 (alignofTy (progOfTUs Libpsl.allFiles).tags ty)) .rw .global
            (witnessGlobBase idx) (fun _ => .byte 0) = some (bid, m1) := by
          simpa [sz, al] using hallocInH
        rw [hallocExpanded] at h
        let blk : Block := ⟨8, 8, .rw, .global, witnessGlobBase idx, (fun _ => .byte 0),
          hbound, by decide, hbase⟩
        have hblkAlloc : (m.alloc 8 8 .rw .global (witnessGlobBase idx) (fun _ => .byte 0)
            hbound (by decide) hbase).2.blocks m.nextBlock = some blk :=
          C99.Proof.alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
        have hmem : m1 = (m.alloc 8 8 .rw .global (witnessGlobBase idx) (fun _ => .byte 0)
            hbound (by decide) hbase).2 := (congrArg Prod.snd hpair).symm
        have hbid : m.nextBlock = bid := congrArg Prod.fst hpair
        have hblk : m1.blocks bid = some blk := by rw [hmem, ← hbid]; exact hblkAlloc
        have hmod : (witnessGlobBase idx).toNat % IntKind.i64.bytes = 0 := by
          simpa [IntKind.bytes, IntKind.bits] using hbase
        have halw : Mem.isAligned blk 0 IntKind.i64.align = true := by
          simpa [Mem.isAligned, Int64.toInt, IntKind.align, IntKind.bytes] using
            (And.intro (by decide : 0 < IntKind.i64.bytes) hmod)
        have hin : Mem.inBounds blk 0 IntKind.i64.bytes = true := by
          simp [Mem.inBounds, Int64.toInt, IntKind.bytes, IntKind.bits, blk]
        have hiv : ∃ src, valAsInt? (ofIntCast .i32 1784989194) =
            some (src, if IntKind.i32.signed then (BitVec.ofInt IntKind.i32.bits 1784989194).toInt
              else ((BitVec.ofInt IntKind.i32.bits 1784989194).toNat : Int)) := by
          exact ⟨.i32, by simp [valAsInt?, ofIntCast]⟩
        obtain ⟨mW, hw⟩ := writeVal_int_any_source_some (m := m1) (b := bid)
          (off := 0) (blk := blk) (ty := ty.stripConst) (k := .i64)
          (v := ofIntCast .i32 1784989194)
          (iv := if IntKind.i32.signed then (BitVec.ofInt IntKind.i32.bits 1784989194).toInt
            else ((BitVec.ofInt IntKind.i32.bits 1784989194).toNat : Int))
          (by simp [ty]) (by simp [ty, CTy.unqual]) hblk (by rfl) halw hin hiv
        have hw' : writeVal m1 bid 0 (ty.stripConst) (ofIntCast .i32 1784989194) = some mW := hw
        simp only [C99.Sem.writeInitVal, C99.Sem.evalConstExpr, bind, Option.bind] at h
        rw [hw'] at h
        simp at h
  have hsuccess : (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns d).isSome = true := by
    cases hres : allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns d with
    | none => exact (hnotnone hres).elim
    | some _ => rfl
  simpa [d, ty] using hsuccess

/-- The pinned `time_t` global initializes successfully. -/
theorem witness_fileTime_allocVarInit {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Psl.pslTU_global__psl_file_time).isSome = true := by
  simpa [Libpsl.Psl.pslTU_global__psl_file_time] using
    (allocVarInit_timeT_i64Lit_isSome (env := env) (m := m) (idx := idx) (ns := ns))

/-- The pinned `maxint` unary constant initializes the const u32 object. -/
theorem witness_maxint_allocVarInit {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Psl.pslTU_global_maxint).isSome = true := by
  let ty : CTy := .const_ (.typedef "punycode_uint" (.int .u32))
  let d : VarDecl := { name := "maxint", ty := ty, init? := some (.expr (.unary .neg (.lit 1))) }
  let sz := max 1 (sizeofTy (progOfTUs Libpsl.allFiles).tags ty)
  let al := max 1 (alignofTy (progOfTUs Libpsl.allFiles).tags ty)
  have hsz : sz = 4 := by simp [sz, ty, sizeofTy, IntKind.bytes, IntKind.bits]
  have hal : al = 4 := by simp [al, ty, alignofTy, IntKind.align, IntKind.bytes, IntKind.bits]
  have hbase : (witnessGlobBase idx).toNat % 4 = 0 := by simp [witnessGlobBase]; omega
  have hbound : 4 < ptrDiffLimit := by decide
  have hnotnone : allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns d ≠ none := by
    intro h
    unfold C99.Sem.allocVarInit at h
    dsimp only [d, ty, resolveDeclTy, CTy.isReadOnly, bind, Option.bind] at h
    cases hallocOrig : allocChecked m sz al .rw .global (witnessGlobBase idx) (fun _ => .byte 0) with
    | none =>
        have halloc := hallocOrig
        unfold allocChecked at halloc
        simp [sz, al, hsz, hal, hbase, hbound] at halloc
    | some a =>
        rcases a with ⟨bid, m1⟩
        have hpair : m.alloc 4 4 .rw .global (witnessGlobBase idx) (fun _ => .byte 0)
            hbound (by decide) hbase = (bid, m1) := by
          simpa [allocChecked, sz, al, hsz, hal, hbase, hbound] using hallocOrig
        have hallocInH : allocChecked m sz al .rw .global (witnessGlobBase idx)
            (fun _ => .byte 0) = some (bid, m1) := hallocOrig
        have hallocExpanded : allocChecked m
            (max 1 (sizeofTy (progOfTUs Libpsl.allFiles).tags ty))
            (max 1 (alignofTy (progOfTUs Libpsl.allFiles).tags ty)) .rw .global
            (witnessGlobBase idx) (fun _ => .byte 0) = some (bid, m1) := by
          simpa [sz, al] using hallocInH
        rw [hallocExpanded] at h
        let blk : Block := ⟨4, 4, .rw, .global, witnessGlobBase idx, (fun _ => .byte 0),
          hbound, by decide, hbase⟩
        have hblkAlloc : (m.alloc 4 4 .rw .global (witnessGlobBase idx) (fun _ => .byte 0)
            hbound (by decide) hbase).2.blocks m.nextBlock = some blk :=
          C99.Proof.alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
        have hmem : m1 = (m.alloc 4 4 .rw .global (witnessGlobBase idx) (fun _ => .byte 0)
            hbound (by decide) hbase).2 := (congrArg Prod.snd hpair).symm
        have hbid : m.nextBlock = bid := congrArg Prod.fst hpair
        have hblk : m1.blocks bid = some blk := by rw [hmem, ← hbid]; exact hblkAlloc
        have hmod : (witnessGlobBase idx).toNat % IntKind.u32.bytes = 0 := by
          simpa [IntKind.bytes, IntKind.bits] using hbase
        have halw : Mem.isAligned blk 0 IntKind.u32.align = true := by
          simpa [Mem.isAligned, Int64.toInt, IntKind.align, IntKind.bytes] using
            (And.intro (by decide : 0 < IntKind.u32.bytes) hmod)
        have hin : Mem.inBounds blk 0 IntKind.u32.bytes = true := by
          simp [Mem.inBounds, Int64.toInt, IntKind.bytes, IntKind.bits, blk]
        have hiv : ∃ src, valAsInt? (ofIntCast .i32 (-1)) = some (src, -1) := by
          exact ⟨.i32, by decide⟩
        obtain ⟨mW, hw⟩ := writeVal_int_any_source_some (m := m1) (b := bid)
          (off := 0) (blk := blk) (ty := ty.stripConst) (k := .u32)
          (v := ofIntCast .i32 (-1)) (iv := -1)
          (by simp [ty]) (by simp [ty, CTy.unqual]) hblk (by rfl) halw hin hiv
        have hw' : writeVal m1 bid 0 (ty.stripConst)
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) = some mW := by
          simpa [ofIntCast] using hw
        have heval : C99.Sem.evalConstExpr (progOfTUs Libpsl.allFiles) env m1 witnessStrBase ns
            (.unary .neg (.lit 1)) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1)), .int .i32, m1, ns) := by
          rfl
        simp only [C99.Sem.writeInitVal, heval, bind, Option.bind] at h
        rw [hw'] at h
        simp at h
  have hsuccess : (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns d).isSome = true := by
    cases hres : allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns d with
    | none => exact (hnotnone hres).elim
    | some _ => rfl
  simpa [Libpsl.Psl.pslTU_global_maxint, d, ty] using hsuccess

/-- `builtin_psl` has no explicit initializer, so its zero-filled const struct allocates directly. -/
theorem witness_builtin_allocVarInit {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Psl.pslTU_global_builtin_psl).isSome = true := by
  have hfacts : sizeofTy (progOfTUs Libpsl.allFiles).tags Libpsl.Contract.ctxTy = 40 ∧
      alignofTy (progOfTUs Libpsl.allFiles).tags Libpsl.Contract.ctxTy = 8 := by
    simp [C99.memberBit, C99.alignUp,
      sizeofTy, alignofTy, sizeofAux, alignofAux, sizeofStructFields, alignofFields,
      CTy.bitWidth?, Libpsl.Contract.ctxTy, Sem.progOfTUs, Sem.progOfScopedTUs,
      collectTagEnv, Libpsl.allFiles, Libpsl.lookupFiles, Libpsl.Psl.pslTU,
      Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU, List.lookup,
      Machine.IntKind.bits, Machine.IntKind.bytes, Machine.IntKind.align]
  have hsizeBase := hfacts.1
  have halignBase := hfacts.2
  have hsize : sizeofTy (progOfTUs Libpsl.allFiles).tags
      Libpsl.Psl.pslTU_global_builtin_psl.ty = 40 := by
    simpa [Libpsl.Psl.pslTU_global_builtin_psl, Libpsl.Contract.ctxTy,
      sizeofTy, sizeofAux] using hsizeBase
  have halign : alignofTy (progOfTUs Libpsl.allFiles).tags
      Libpsl.Psl.pslTU_global_builtin_psl.ty = 8 := by
    simpa [Libpsl.Psl.pslTU_global_builtin_psl, Libpsl.Contract.ctxTy,
      alignofTy, alignofAux] using halignBase
  have hsizeConst : sizeofTy (progOfTUs Libpsl.allFiles).tags
      (CTy.const_ Libpsl.Contract.ctxTy) = 40 := by
    simpa [sizeofTy, sizeofAux, Libpsl.Contract.ctxTy] using hsizeBase
  have halignConst : alignofTy (progOfTUs Libpsl.allFiles).tags
      (CTy.const_ Libpsl.Contract.ctxTy) = 8 := by
    simpa [alignofTy, alignofAux, Libpsl.Contract.ctxTy] using halignBase
  have hbound : max 1 (sizeofTy (progOfTUs Libpsl.allFiles).tags
      Libpsl.Psl.pslTU_global_builtin_psl.ty) < ptrDiffLimit := by rw [hsize]; decide
  have halpos : 0 < max 1 (alignofTy (progOfTUs Libpsl.allFiles).tags
      Libpsl.Psl.pslTU_global_builtin_psl.ty) := by rw [halign]; decide
  have hbase : (witnessGlobBase idx).toNat % max 1
      (alignofTy (progOfTUs Libpsl.allFiles).tags
        Libpsl.Psl.pslTU_global_builtin_psl.ty) = 0 := by rw [halign]; simp [witnessGlobBase]; omega
  have hboundConst : max 1 (sizeofTy (progOfTUs Libpsl.allFiles).tags
      (Libpsl.Contract.ctxTy.const_)) < ptrDiffLimit := by
    rw [hsizeConst]
    decide
  have halposConst : 0 < max 1 (alignofTy (progOfTUs Libpsl.allFiles).tags
      (Libpsl.Contract.ctxTy.const_)) := by
    rw [halignConst]
    decide
  have hbaseConst : (witnessGlobBase idx).toNat % max 1
      (alignofTy (progOfTUs Libpsl.allFiles).tags
        (Libpsl.Contract.ctxTy.const_)) = 0 := by
    rw [halignConst]
    simp [witnessGlobBase]
    omega
  simp only [Libpsl.Contract.ctxTy] at hboundConst halposConst hbaseConst
  unfold C99.Sem.allocVarInit
  simp only [C99.Sem.resolveDeclTy, Libpsl.Psl.pslTU_global_builtin_psl,
    Option.isSome, bind, Option.bind, C99.Sem.allocChecked]
  rw [dite_eq_left hboundConst, dite_eq_left halposConst, dite_eq_left hbaseConst]
  simp

/-- The pinned checksum string array initializes within its declared block. -/
theorem witness_checksum_allocVarInit {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Psl.pslTU_global__psl_sha1_checksum).isSome = true := by
  have hlen : "ecd73e513368ee32a1d0c8b3efac6c838fa02540".utf8ByteSize = 40 := by decide
  have hbound : "ecd73e513368ee32a1d0c8b3efac6c838fa02540".utf8ByteSize + 1 < ptrDiffLimit := by
    rw [hlen]
    decide
  simpa [Libpsl.Psl.pslTU_global__psl_sha1_checksum, hlen] using
    (allocVarInit_str_isSome (prog := progOfTUs Libpsl.allFiles) (env := env) (m := m)
      (base := witnessGlobBase) (strBase := witnessStrBase) (idx := idx) (ns := ns)
      (name := "_psl_sha1_checksum") (s := "ecd73e513368ee32a1d0c8b3efac6c838fa02540")
      (by omega) hbound)

/-- The pinned source filename string array initializes within its declared block. -/
theorem witness_filename_allocVarInit {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Psl.pslTU_global__psl_filename).isSome = true := by
  have hlen : "public_suffix_list.dat".utf8ByteSize = 22 := by decide
  have hbound : "public_suffix_list.dat".utf8ByteSize + 1 < ptrDiffLimit := by
    rw [hlen]
    decide
  simpa [Libpsl.Psl.pslTU_global__psl_filename, hlen] using
    (allocVarInit_str_isSome (prog := progOfTUs Libpsl.allFiles) (env := env) (m := m)
      (base := witnessGlobBase) (strBase := witnessStrBase) (idx := idx) (ns := ns)
      (name := "_psl_filename") (s := "public_suffix_list.dat")
      (by omega) hbound)

/-- The pinned distribution filename is an empty but NUL-terminated string array. -/
theorem witness_distFilename_allocVarInit {env : Env} {m : Mem} {idx ns : Nat} :
    (allocVarInit (progOfTUs Libpsl.allFiles) env m witnessGlobBase witnessStrBase idx ns
      Libpsl.Psl.pslTU_global__psl_dist_filename).isSome = true := by
  have hlen : ("" : String).utf8ByteSize = 0 := by decide
  have hbound : ("" : String).utf8ByteSize + 1 < ptrDiffLimit := by
    rw [hlen]
    decide
  simpa [Libpsl.Psl.pslTU_global__psl_dist_filename] using
    (allocVarInit_str_isSome (prog := progOfTUs Libpsl.allFiles) (env := env) (m := m)
      (base := witnessGlobBase) (strBase := witnessStrBase) (idx := idx) (ns := ns)
      (name := "_psl_dist_filename") (s := "") (by omega) hbound)

/-- Every linked global declaration succeeds with the concrete address assignment above. The
large table payload is handled by its bounded `intSeq` lemma rather than kernel-reducing all bytes
inside the global-list loop. -/
theorem witness_allGlobalAllocations :
    ∀ (i n : Nat) (e : Env) (mm : Mem) (item : Linkage × VarDecl),
      item ∈ (progOfTUs Libpsl.allFiles).globals →
      (allocVarInit (progOfTUs Libpsl.allFiles) e mm witnessGlobBase witnessStrBase i n
        item.2).isSome = true := by
  intro i n e mm item hmem
  rw [witnessLinkedGlobals, witnessPslGlobals] at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness_table_allocVarInit
  · exact witness_kDafsa_allocVarInit (by simp [witnessGlobBase]; omega)
  · exact witness_fileTime_allocVarInit
  · exact witness_nsuffixes_allocVarInit
  · exact witness_nexceptions_allocVarInit
  · exact witness_nwildcards_allocVarInit
  · exact witness_checksum_allocVarInit
  · exact witness_filename_allocVarInit
  · exact witness_builtin_allocVarInit
  · exact witness_distFilename_allocVarInit
  · exact witness_maxint_allocVarInit

/-- If every function has no collected static locals, the `initStatics` fold succeeds. -/
theorem initStatics_isSome_of_noStatics {base strBase : Nat → UInt64} {prog : Prog} {gEnv : Env}
    {fns : List FnDef} {idx ns : Nat} {m : Mem} {acc : List (String × Env)}
    (hstat : ∀ f ∈ fns, collectFnStatics f.body = []) :
    (initProg.initStatics base strBase prog gEnv idx ns m acc fns).isSome = true := by
  induction fns generalizing idx ns m acc with
  | nil => simp [initProg.initStatics]
  | cons f rest ih =>
      unfold initProg.initStatics
      rw [hstat f (.head _)]
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
      exact ih (fun g hg => hstat g (.tail _ hg))

/-- The outer initializer composes its three successful stages directly. -/
theorem initProg_isSome_of_stages {tus : List TU} {globBase staticBase strBase : Nat → UInt64}
    {errnoBase : UInt64} {eb : BlockId} {em : Mem} {gEnv : Env} {gm : Mem} {gns : Nat}
    {fnStatics : List (String × Env)} {m2 : Mem}
    (he : allocChecked Mem.empty 4 4 .rw .global errnoBase (fun _ => .byte 0) = some (eb, em))
    (hg : initProg.initGlobs globBase strBase (progOfTUs tus) 0 0
      [("errno", eb, .int .i32)] em (progOfTUs tus).globals = some (gEnv, gm, gns))
    (hs : initProg.initStatics staticBase strBase (progOfTUs tus) gEnv 0 gns gm []
      (((linkTUs tus).flatMap (·.items)).filterMap (fun | .fnDef f => some f | _ => none)) =
        some (fnStatics, m2)) :
    (initProg tus globBase staticBase strBase errnoBase).isSome = true := by
  unfold initProg
  dsimp
  apply Option.isSome_iff_exists.mpr
  let prog0 := progOfTUs tus
  let prog := { prog0 with
    globalEnv := gEnv
    fnStatics := fun s => (fnStatics.lookup s).getD [] ++ bindTUScope gEnv [] (prog0.fnStatics s) }
  refine ⟨(prog, gEnv, m2, { errnoBlk := eb }), ?_⟩
  simp only [he, hg, Option.bind]
  cases hstat : initProg.initStatics staticBase strBase (progOfTUs tus) gEnv 0 gns gm []
      (((linkTUs tus).flatMap (·.items)).filterMap (fun | .fnDef f => some f | _ => none)) with
  | none => simp [hstat] at hs
  | some result =>
      have hresult : result = (fnStatics, m2) := Option.some.inj (hstat.symm.trans hs)
      cases hresult
      rfl

/-- The x86-64 assignment yields a full, initialized `-Druntime=no` program for `allFiles`.
The statement is deliberately nonvacuous: it proves `initProg` returns `some`, including errno,
all eleven global objects, and the empty-static initialization pass. -/
theorem initProg_allFiles_witness :
    (initProg Libpsl.allFiles witnessGlobBase witnessStaticBase witnessStrBase witnessErrnoBase).isSome = true := by
  have herrno : ∃ eb em,
      allocChecked Mem.empty 4 4 .rw .global witnessErrnoBase (fun _ => .byte 0) = some (eb, em) := by
    refine ⟨Mem.empty.nextBlock,
      (Mem.empty.alloc 4 4 .rw .global witnessErrnoBase (fun _ => .byte 0)
        (by decide) (by decide) (by decide)).2, ?_⟩
    unfold allocChecked
    rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide)]
    rfl
  obtain ⟨eb, em, he⟩ := herrno
  have hglob := initGlobs_isSome_of_allocVarInit
    (prog := progOfTUs Libpsl.allFiles) (base := witnessGlobBase) (strBase := witnessStrBase)
    (idx := 0) (ns := 0) (env := [("errno", eb, .int .i32)]) (m := em)
    (items := (progOfTUs Libpsl.allFiles).globals) witness_allGlobalAllocations
  cases hg : initProg.initGlobs witnessGlobBase witnessStrBase (progOfTUs Libpsl.allFiles)
      0 0 [("errno", eb, .int .i32)] em (progOfTUs Libpsl.allFiles).globals with
  | none => simp [hg] at hglob
  | some ge =>
      rcases ge with ⟨gEnv, gm, gns⟩
      have hstat : ∀ f ∈
          (Libpsl.allFiles.flatMap (·.items)).filterMap (fun | .fnDef f => some f | _ => none),
          collectFnStatics f.body = [] := by
        exact allFiles_noStatics
      have hs := initStatics_isSome_of_noStatics (base := witnessStaticBase)
        (strBase := witnessStrBase) (prog := progOfTUs Libpsl.allFiles) (gEnv := gEnv)
        (fns := (Libpsl.allFiles.flatMap (·.items)).filterMap
          (fun | .fnDef f => some f | _ => none)) (idx := 0) (ns := gns) (m := gm) (acc := []) hstat
      cases hsres : initProg.initStatics witnessStaticBase witnessStrBase
          (progOfTUs Libpsl.allFiles) gEnv 0 gns gm []
          ((Libpsl.allFiles.flatMap (·.items)).filterMap
            (fun | .fnDef f => some f | _ => none)) with
      | none => simp [hsres] at hs
      | some statics =>
          apply initProg_isSome_of_stages he hg
          simpa only [C99.Proof.linkTUs_of_noFunctionAliases allFiles_noFunctionAliases] using hsres

end Libpsl.Proof
