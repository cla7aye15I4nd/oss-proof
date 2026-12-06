import Zlib.Code.«trees.c»
import Zlib.Proof.Core.SymHeapBridge
import Zlib.Proof.Math.Trees
import VCGen.LibcSpecs

/-!
# Safety & Bounded-Termination Proofs for `trees.c` Core & Bit-Output Functions (`Zlib.Proof.TreesCore`)

Provides:
1. Schema completeness (`internalStateSchemaComplete`, `zStreamSchemaComplete`), typed
   field extractors (`u16`/`u64`/`i32`), `DeflateStateInv` <-> `StructAt` / `StackSlotExt` bridges,
   `LibGlobalsOk` RO-global transfer, byte-range `Sem.readVal` framing, and `treesBaseSpecs` (`memcpy`).
2. `BitStreamHeap` symbolic heap abstraction for `deflate_state` + `pending_buf` with reusable
   VCGen stepping lemmas (`vc_put_byte`, `vc_put_short`, `vc_send_bits`, `to_deflateStateInv`).
3. Verified `vcFn` + `FrozenCallSpec` proofs for leaf & bit-output functions of `Zlib/Code/trees.c.lean`.
-/

namespace Zlib.Proof.TreesCore

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.Math.Trees

set_option maxRecDepth 4096

abbrev BV8 := BitVec IntKind.u8.bits
abbrev BV16 := BitVec IntKind.u16.bits
abbrev BV32 := BitVec IntKind.i32.bits
abbrev BVU32 := BitVec IntKind.u32.bits
abbrev BV64 := BitVec IntKind.u64.bits

theorem cmpOrd_gt_true {a b : Int} (h : b < a) : Sem.cmpOrd .gt a b = true := by
  unfold Sem.cmpOrd; exact decide_eq_true h
theorem cmpOrd_gt_false {a b : Int} (h : ¬ b < a) : Sem.cmpOrd .gt a b = false := by
  unfold Sem.cmpOrd; exact decide_eq_false h
theorem cmpOrd_ge_true {a b : Int} (h : b ≤ a) : Sem.cmpOrd .ge a b = true := by
  unfold Sem.cmpOrd; exact decide_eq_true h
theorem cmpOrd_ge_false {a b : Int} (h : ¬ b ≤ a) : Sem.cmpOrd .ge a b = false := by
  unfold Sem.cmpOrd; exact decide_eq_false h
theorem cmpOrd_eq_true {a b : Int} (h : a = b) : Sem.cmpOrd .eq a b = true := by
  unfold Sem.cmpOrd; exact beq_iff_eq.mpr h
theorem cmpOrd_eq_false {a b : Int} (h : a ≠ b) : Sem.cmpOrd .eq a b = false := by
  unfold Sem.cmpOrd; exact beq_false_of_ne h
theorem cmpOrd_lt_true {a b : Int} (h : a < b) : Sem.cmpOrd .lt a b = true := by
  unfold Sem.cmpOrd; exact decide_eq_true h
theorem cmpOrd_lt_false {a b : Int} (h : ¬ a < b) : Sem.cmpOrd .lt a b = false := by
  unfold Sem.cmpOrd; exact decide_eq_false h
theorem cmpOrd_le_true {a b : Int} (h : a ≤ b) : Sem.cmpOrd .le a b = true := by
  unfold Sem.cmpOrd; exact decide_eq_true h
theorem cmpOrd_le_false {a b : Int} (h : ¬ a ≤ b) : Sem.cmpOrd .le a b = false := by
  unfold Sem.cmpOrd; exact decide_eq_false h
theorem cmpOrd_ne_true {a b : Int} (h : a ≠ b) : Sem.cmpOrd .ne a b = true := by
  unfold Sem.cmpOrd; simp [h]
theorem cmpOrd_ne_false {a b : Int} (h : a = b) : Sem.cmpOrd .ne a b = false := by
  unfold Sem.cmpOrd; simp [h]

/-! ## 1. Schema Completeness, Byte-Range Framing & `DeflateStateInv` Bridges -/

theorem internalStateSchemaComplete :
    StructSchemaComplete (progOfTUs Zlib.allFiles).tags internalStateSchema := by
  intro fld foff fty hfl
  by_cases hmem_nm : fld ∈ internalStateSchema.fields.map (·.name)
  · rcases List.mem_map.mp hmem_nm with ⟨fd, hmem, rfl⟩
    have hfl' := internalStateLayoutOK.fieldLayoutSome fd hmem
    rw [hfl'] at hfl
    injection hfl with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact ⟨fd, hmem, rfl, rfl, rfl⟩
  · dsimp only [internalStateSchema] at hfl hmem_nm
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem_nm
    rw [fieldLayout_internal_state_eq] at hfl
    rcases hmem_nm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
      h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49,
      h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61⟩
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
      h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49,
      h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, ↓reduceIte] at hfl
    cases hfl

theorem internalStateSchemaComplete_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    StructSchemaComplete prog.tags internalStateSchema :=
  h.base.prog_tags_eq ▸ internalStateSchemaComplete

macro "trees_schema_field_tac" : tactic => `(tactic|
  (try dsimp only [internalStateSchema, zStreamSchema, treeDescSchema, staticTreeDescSchema, ctDataSchema]
   vc_schema_field_tac))

theorem fd_strm : internalStateSchema.field? "strm" =
    some ⟨"strm", 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), 8, 8⟩ := rfl
theorem fd_status : internalStateSchema.field? "status" =
    some ⟨"status", 8, .int .i32, 4, 4⟩ := rfl
theorem fd_pending_buf : internalStateSchema.field? "pending_buf" =
    some ⟨"pending_buf", 16, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩ := rfl
theorem fd_pending_buf_size : internalStateSchema.field? "pending_buf_size" =
    some ⟨"pending_buf_size", 24, .typedef "ulg" (.int .u64), 8, 8⟩ := rfl
theorem fd_pending_out : internalStateSchema.field? "pending_out" =
    some ⟨"pending_out", 32, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩ := rfl
theorem fd_pending : internalStateSchema.field? "pending" =
    some ⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩ := rfl
theorem fd_level : internalStateSchema.field? "level" =
    some ⟨"level", 196, .int .i32, 4, 4⟩ := rfl
theorem fd_strategy : internalStateSchema.field? "strategy" =
    some ⟨"strategy", 200, .int .i32, 4, 4⟩ := rfl
theorem fd_dyn_ltree : internalStateSchema.field? "dyn_ltree" =
    some ⟨"dyn_ltree", 212, .array (.structTy "ct_data_s") (some 573), 2292, 2⟩ := rfl
theorem fd_dyn_dtree : internalStateSchema.field? "dyn_dtree" =
    some ⟨"dyn_dtree", 2504, .array (.structTy "ct_data_s") (some 61), 244, 2⟩ := rfl
theorem fd_bl_tree : internalStateSchema.field? "bl_tree" =
    some ⟨"bl_tree", 2748, .array (.structTy "ct_data_s") (some 39), 156, 2⟩ := rfl
theorem fd_l_desc : internalStateSchema.field? "l_desc" =
    some ⟨"l_desc", 2904, .structTy "tree_desc_s", 24, 8⟩ := rfl
theorem fd_d_desc : internalStateSchema.field? "d_desc" =
    some ⟨"d_desc", 2928, .structTy "tree_desc_s", 24, 8⟩ := rfl
theorem fd_bl_desc : internalStateSchema.field? "bl_desc" =
    some ⟨"bl_desc", 2952, .structTy "tree_desc_s", 24, 8⟩ := rfl
theorem fd_bl_count : internalStateSchema.field? "bl_count" =
    some ⟨"bl_count", 2976, .array (.typedef "ush" (.int .u16)) (some 16), 32, 2⟩ := rfl
theorem fd_heap : internalStateSchema.field? "heap" =
    some ⟨"heap", 3008, .array (.int .i32) (some 573), 2292, 4⟩ := rfl
theorem fd_heap_len : internalStateSchema.field? "heap_len" =
    some ⟨"heap_len", 5300, .int .i32, 4, 4⟩ := rfl
theorem fd_heap_max : internalStateSchema.field? "heap_max" =
    some ⟨"heap_max", 5304, .int .i32, 4, 4⟩ := rfl
theorem fd_depth : internalStateSchema.field? "depth" =
    some ⟨"depth", 5308, .array (.typedef "uch" (.int .u8)) (some 573), 573, 1⟩ := rfl
theorem fd_sym_buf : internalStateSchema.field? "sym_buf" =
    some ⟨"sym_buf", 5888, .ptr (.typedef "uchf" (.typedef "uch" (.int .u8))), 8, 8⟩ := rfl
theorem fd_lit_bufsize : internalStateSchema.field? "lit_bufsize" =
    some ⟨"lit_bufsize", 5896, .typedef "uInt" (.int .u32), 4, 4⟩ := rfl
theorem fd_sym_next : internalStateSchema.field? "sym_next" =
    some ⟨"sym_next", 5900, .typedef "uInt" (.int .u32), 4, 4⟩ := rfl
theorem fd_sym_end : internalStateSchema.field? "sym_end" =
    some ⟨"sym_end", 5904, .typedef "uInt" (.int .u32), 4, 4⟩ := rfl
theorem fd_opt_len : internalStateSchema.field? "opt_len" =
    some ⟨"opt_len", 5912, .typedef "ulg" (.int .u64), 8, 8⟩ := rfl
theorem fd_static_len : internalStateSchema.field? "static_len" =
    some ⟨"static_len", 5920, .typedef "ulg" (.int .u64), 8, 8⟩ := rfl
theorem fd_matches : internalStateSchema.field? "matches" =
    some ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩ := rfl
theorem fd_bi_buf : internalStateSchema.field? "bi_buf" =
    some ⟨"bi_buf", 5936, .typedef "ush" (.int .u16), 2, 2⟩ := rfl
theorem fd_bi_valid : internalStateSchema.field? "bi_valid" =
    some ⟨"bi_valid", 5940, .int .i32, 4, 4⟩ := rfl
theorem fd_bi_used : internalStateSchema.field? "bi_used" =
    some ⟨"bi_used", 5944, .int .i32, 4, 4⟩ := rfl

theorem readVal_eq_of_bytes_agree {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId}
    {blk1 blk2 : Block} {off : Int64} {ty : CTy}
    (hb1 : m1.blocks b = some blk1) (hb2 : m2.blocks b = some blk2)
    (hsz : blk2.size = blk1.size) (hbase : blk2.baseAddr = blk1.baseAddr)
    (hbytes : ∀ i < sizeofTy tags ty,
      blk2.bytes (off.toInt.toNat + i) = blk1.bytes (off.toInt.toNat + i)) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  have hal_eq : ∀ al, Mem.isAligned blk2 off al = Mem.isAligned blk1 off al := fun al => by
    simp [Mem.isAligned, hbase]
  have hrb : ∀ len, len ≤ sizeofTy tags ty →
      m2.readBytes b off len = m1.readBytes b off len := by
    intro len hlen
    unfold Mem.readBytes
    rw [hb1, hb2]
    dsimp only [bind, Option.bind]
    have hin_eq : Mem.inBounds blk2 off len = Mem.inBounds blk1 off len := by
      simp [Mem.inBounds, hsz]
    rw [hin_eq]
    cases hin : Mem.inBounds blk1 off len with
    | false => rfl
    | true =>
      simp only [guard_true, pure, Pure.pure, Option.some.injEq]
      apply List.map_congr_left
      intro i hi
      exact hbytes i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hlen)
  unfold Sem.readVal
  cases hu : ty.unqual with
  | «int» k =>
    have hle : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hle]
  | ptr _ =>
    have hle : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hle]
  | array _ _ => rfl
  | enumTy _ isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hle : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]
      cases isU <;> unfold sizeofTy sizeofAux <;> decide
    simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hle]
  | fnPtr _ _ _ =>
    have hle : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [hb1, hb2, hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hle]
  | bitField base w sh =>
    have hle : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [CTy.intKind?, bind, Option.bind]
    simp only [hrb _ hle]
  | vaList =>
    have hle : 24 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have h24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [h24, bind, Option.bind]
    rw [hrb 24 hle]
  | bool =>
    have hle : 1 ≤ sizeofTy tags ty := by rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [bind, Option.bind]; rw [hrb 1 hle]
  | flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => rfl
    | some ik =>
      have hle : ik.bytes ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
      simp only [hb1, hb2, hal_eq, bind, Option.bind]
      congr 2; funext _; rw [hrb ik.bytes hle]
  | «void» | const_ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _
  | aligned _ _ | atomic _ | int128 _ | vector _ _ => rfl

private theorem readVal_int_inv_of_unqual_tr {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {ik : IntKind} {val : Val}
    (hty : ty.unqual = .int ik)
    (hrd : Sem.readVal tags m b off ty = some val) :
    ∃ bv : BitVec ik.bits, val = .int ik bv := by
  unfold Sem.readVal at hrd
  rw [hty] at hrd
  dsimp only [CTy.intKind?, CTy.unqual] at hrd
  cases hb : m.blocks b with
  | none => rw [hb] at hrd; cases hrd
  | some blk =>
    rw [hb] at hrd
    dsimp only [bind, Option.bind] at hrd
    cases hal : Mem.isAligned blk off ik.align with
    | false => rw [hal] at hrd; simp [guard] at hrd
    | true =>
      rw [hal] at hrd
      simp only [guard_true] at hrd
      cases hrb : m.readBytes b off ik.bytes with
      | none => rw [hrb] at hrd; cases hrd
      | some bs =>
        rw [hrb] at hrd
        dsimp only [bind, Option.bind] at hrd
        cases hdec : Mem.decodeInt ik bs with
        | none => rw [hdec] at hrd; cases hrd
        | some bv =>
          rw [hdec] at hrd
          simp only [pure, Pure.pure, Option.some.injEq] at hrd
          exact ⟨bv, hrd.symm⟩

theorem readVal_u16_of_readNatField?_schema {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u16)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 16 ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty =
        some (.int .u16 (BitVec.ofNat IntKind.u16.bits n)) := by
  unfold readNatField? at hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hrn
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    obtain ⟨bv, rfl⟩ := readVal_int_inv_of_unqual_tr hfty hrd
    simp only [hrf, bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte,
      Option.some.injEq] at hrn
    subst hrn
    have hlt : bv.toNat < 2 ^ 16 := by simpa [IntKind.bits] using bv.isLt
    exact ⟨hlt, by simpa using hrd⟩

theorem readVal_u64_of_readNatField?_schema {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u64)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 64 ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits n)) := by
  unfold readNatField? at hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hrn
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    obtain ⟨bv, rfl⟩ := readVal_int_inv_of_unqual_tr hfty hrd
    simp only [hrf, bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte,
      Option.some.injEq] at hrn
    subst hrn
    have hlt : bv.toNat < 2 ^ 64 := by simpa [IntKind.bits] using bv.isLt
    exact ⟨hlt, by simpa using hrd⟩

theorem readVal_i32_of_readNatField?_schema {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 31 ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (n : Int))) := by
  unfold readNatField? at hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hrn
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    obtain ⟨bv, rfl⟩ := readVal_int_inv_of_unqual_tr hfty hrd
    simp only [hrf, bind, Option.bind, IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrn
    split at hrn
    · rename_i hge
      injection hrn with hn
      subst hn
      have hlt : bv.toInt < 2 ^ 31 := by simpa [IntKind.bits] using BitVec.toInt_lt (x := bv)
      have hcast : ((bv.toInt.toNat : Int)) = bv.toInt := Int.toNat_of_nonneg hge
      exact ⟨by omega, by simpa [hcast] using hrd⟩
    · cases hrn

theorem StructAt.readNatField?_u16
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {stTag fld : String} {fd : FieldDesc} {bv : BitVec IntKind.u16.bits} {n : Nat}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy stTag := by rfl)
    (hf : schema.field? fld = some fd := by trees_schema_field_tac)
    (hv : vals fld = some (.int .u16 bv) := by vc_field_vals_tac)
    (hn : bv.toNat = n := by zlib_bv_val_tac) :
    readNatField? tags m (.ptr b off) stTag fld = some n := by
  subst hn
  unfold readNatField?
  rw [hs.readField?_eq hty hf hv]
  rfl

theorem StructAt.readNatField?_i32_of_nonneg
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {stTag fld : String} {fd : FieldDesc} {bv : BitVec IntKind.i32.bits} {n : Nat}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy stTag := by rfl)
    (hf : schema.field? fld = some fd := by trees_schema_field_tac)
    (hv : vals fld = some (.int .i32 bv) := by vc_field_vals_tac)
    (hge : 0 ≤ bv.toInt) (hn : bv.toInt.toNat = n) :
    readNatField? tags m (.ptr b off) stTag fld = some n := by
  subst hn
  unfold readNatField?
  rw [hs.readField?_eq hty hf hv]
  simp only [bind, Option.bind, IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]

theorem DeflateStateInvCore.to_structAt_empty {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {strmPtr : Val} {dw : DeflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCore prog.tags gEnv m strmPtr dw) :
    StructAt prog.tags m dw.stBid 0 internalStateSchema true FieldVals.empty := by
  have hok := internalStateLayoutOK_of_init h
  have hrf_strm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some strmPtr :=
    hinv.2.2.2.2.2.2.2.1
  unfold readField? at hrf_strm
  rw [h.base.prog_tags_eq, fieldLayout_internal_state_strm, ← h.base.prog_tags_eq] at hrf_strm
  simp only [Int.ofNat_zero, bind, Option.bind] at hrf_strm
  have hrd_ptr : Sem.readVal prog.tags m dw.stBid 0
      (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))) = some strmPtr := by
    simpa [Sem.readVal, CTy.unqual] using hrf_strm
  exact HeapRwBlock.to_structAt_of_aligned hok hinv.2.1
    (fun blk hb => isAligned_8_of_readVal_ptr hb hrd_ptr)

theorem DeflateStateInvCore.stBid_ne_pbufBid {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInvCore tags gEnv m strmPtr dw) :
    dw.stBid ≠ dw.pbufBid := by
  have hnd := hinv.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hnd
  exact hnd.1.2.2.2

theorem DeflateStateInvCore.strm_blk_some {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCore prog.tags gEnv m (.ptr sb soff) dw) :
    (m.blocks sb).isSome = true := by
  have hst_f := hinv.2.2.1
  cases hb : m.blocks sb with
  | some _ => rfl
  | none =>
    exfalso
    unfold readField? Sem.readVal Mem.readBytes at hst_f
    rw [h.base.prog_tags_eq, fieldLayout_z_stream_s_state] at hst_f
    simp [hb, CTy.unqual] at hst_f

theorem stackSlotExt_deflateStateInvCore {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hinv : DeflateStateInvCore prog.tags gEnv m_clean (.ptr sb soff) dw) :
    DeflateStateInvCore prog.tags gEnv m (.ptr sb soff) dw := by
  have hsb_some := DeflateStateInvCore.strm_blk_some h hinv
  rcases Option.isSome_iff_exists.mp hsb_some with ⟨sblk, hsblk⟩
  have hsb_eq : m.blocks sb = m_clean.blocks sb := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine DeflateStateInvCore.congr_blocks
    (fun b hb => hslot.agree b (hslot.not_mem_of_some (hinv.owned_heap b hb).choose_spec.1))
    ⟨readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
     readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
     readField?_congr_block prog.tags hsb_eq⟩ hinv

theorem stackSlotExt_deflateStateInv {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hinv : DeflateStateInv prog.tags gEnv m_clean (.ptr sb soff) dw) :
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw := by
  have hsb_some := DeflateStateInvCore.strm_blk_some h hinv.1
  rcases Option.isSome_iff_exists.mp hsb_some with ⟨sblk, hsblk⟩
  have hsb_eq : m.blocks sb = m_clean.blocks sb := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine DeflateStateInv.congr_blocks
    (fun b hb => hslot.agree b (hslot.not_mem_of_some (hinv.owned_heap b hb).choose_spec.1))
    ⟨readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
     readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
     readField?_congr_block prog.tags hsb_eq⟩ hinv

theorem stackSlotExt_drop_deflateStateInv {tags : TypeEnv} {gEnv : Env}
    {m_clean m m_after : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hsb_not : sb ∉ bs)
    (hinv_a : DeflateStateInv tags gEnv m_after (.ptr sb soff) dw) :
    DeflateStateInv tags gEnv (dropBlks m_after bs) (.ptr sb soff) dw := by
  have hsb_eq : (dropBlks m_after bs).blocks sb = m_after.blocks sb :=
    dropBlks_blocks_not_mem m_after bs hsb_not
  refine DeflateStateInv.congr_blocks ?_
    ⟨readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq⟩ hinv_a
  intro b hb
  obtain ⟨blk', hb', hk', _⟩ := hinv_a.owned_heap b hb
  exact dropBlks_blocks_not_mem m_after bs
    (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1

theorem deflateStateInvCore_congr_all {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hinv : DeflateStateInvCore tags gEnv m1 (.ptr sb soff) dw) :
    DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw :=
  DeflateStateInvCore.congr_blocks (fun b _ => hblks b)
    ⟨readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb)⟩ hinv

theorem deflateStateInv_congr_all {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw :=
  DeflateStateInv.congr_blocks (fun b _ => hblks b)
    ⟨readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb)⟩ hinv

theorem stackSlotExt_deflateStateInvCore_back {tags : TypeEnv} {gEnv : Env}
    {m_clean m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hsb_not : sb ∉ bs)
    (hinv_m : DeflateStateInvCore tags gEnv m (.ptr sb soff) dw) :
    DeflateStateInvCore tags gEnv m_clean (.ptr sb soff) dw := by
  have hsb_c : m_clean.blocks sb = m.blocks sb := (hslot.agree sb hsb_not).symm
  refine DeflateStateInvCore.congr_blocks ?_
    ⟨readField?_congr_block tags hsb_c, readField?_congr_block tags hsb_c,
     readField?_congr_block tags hsb_c, readField?_congr_block tags hsb_c,
     readField?_congr_block tags hsb_c⟩ hinv_m
  intro b hb
  obtain ⟨blk, hbm, hbk, _⟩ := hinv_m.owned_heap b hb
  have hb_not : b ∉ bs := fun hm => by
    obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack b hm
    rw [hbm] at hsblk; cases hsblk; rw [hbk] at hsk; cases hsk
  exact (hslot.agree b hb_not).symm

theorem stackSlotExt_deflateStateInv_back {tags : TypeEnv} {gEnv : Env}
    {m_clean m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hsb_not : sb ∉ bs)
    (hinv_m : DeflateStateInv tags gEnv m (.ptr sb soff) dw) :
    DeflateStateInv tags gEnv m_clean (.ptr sb soff) dw := by
  have hsb_c : m_clean.blocks sb = m.blocks sb := (hslot.agree sb hsb_not).symm
  refine DeflateStateInv.congr_blocks ?_
    ⟨readField?_congr_block tags hsb_c, readField?_congr_block tags hsb_c,
     readField?_congr_block tags hsb_c, readField?_congr_block tags hsb_c,
     readField?_congr_block tags hsb_c⟩ hinv_m
  intro b hb
  obtain ⟨blk, hbm, hbk, _⟩ := hinv_m.1.owned_heap b hb
  have hb_not : b ∉ bs := fun hm => by
    obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack b hm
    rw [hbm] at hsblk; cases hsblk; rw [hbk] at hsk; cases hsk
  exact (hslot.agree b hb_not).symm

theorem libGlobals_ro_block_eq {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {b : BlockId} {blk : Block}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hb : m0.blocks b = some blk) (hro : blk.perm = .ro) :
    m.blocks b = some blk := by
  have hne : b ≠ os0.errnoBlk := by
    intro heq; subst heq
    obtain ⟨eblk, heblk, _, _, hrw, _, _⟩ := h.base.errno_blk
    rw [heblk] at hb; cases hb; rw [hrw] at hro; cases hro
  exact (hlib.2.2.roGlobals b (by simp [hb]) hne).trans hb

theorem zlibExt_memcpy_iff_tr (userExt : ExtHandler) :
    ∀ args m os out, zlibExt userExt "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out := by
  intro args m os out
  dsimp [zlibExt]
  have h2 : isStdLibcSym "memcpy" = true := by decide
  simp [h2]

noncomputable def treesBaseSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_tr userExt))

/-! ## 2. `BitStreamHeap` Abstraction & `put_byte` / `put_short` / `send_bits` -/

/-- Byte offset `off` inside `internal_state` lies outside every field named in `written`. -/
def OutsideStFields (written : List String) (off : Nat) : Prop :=
  ∀ f ∈ internalStateSchema.fields, f.name ∈ written → ¬ (f.off ≤ off ∧ off < f.off + f.sz)

/-- Symbolic heap state for `deflate_state` at `(stBid, 0)` plus `pending_buf` at `(pbufBid, 0)`.
Tracks exact written byte range `[pend0, pend)` in `pbufBid` (and leaves `pbufBid` untouched
in `LocalEffect` when `pend = pend0`) and byte-exact preservation of `stBid` outside `writtenSt`. -/
structure BitStreamHeap (tags : TypeEnv) (mInit : Mem) (osInit : OSState)
    (m : Mem) (os : OSState)
    (stBid pbufBid : BlockId) (pbsz pend0 pend : Nat)
    (biBuf : BV16) (biValid : Nat) (writtenSt : List String) : Prop where
  hne : stBid ≠ pbufBid
  eff : LocalEffect mInit m osInit os
    (if pend0 = pend then [(stBid, 0, 5968)] else [(stBid, 0, 5968), (pbufBid, pend0, pend)])
    (fun _ => False) (fun _ => False) (fun _ => False)
  sAt : StructAt tags m stBid 0 internalStateSchema true
    ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
      "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
      "bi_buf" (.int .u16 biBuf)).set
      "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int))))
  stBytes : ∀ sblk0 sblk, mInit.blocks stBid = some sblk0 → m.blocks stBid = some sblk →
    ∀ off, OutsideStFields writtenSt off → sblk.bytes off = sblk0.bytes off
  pbufBlk : ∃ blk, m.blocks pbufBid = some blk ∧ blk.perm = .rw ∧ pbsz ≤ blk.size ∧
    (∀ i, pend0 ≤ i → i < pend → ∃ u : UInt8, blk.bytes i = .byte u)
  pendMono : pend0 ≤ pend
  pendLe : pend ≤ pbsz
  pbszLt : pbsz < 2 ^ 63
  bvLe : biValid ≤ 16

theorem BitStreamHeap.init {tags : TypeEnv} {m : Mem} {os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend : Nat} {biBuf : BV16} {biValid : Nat}
    (hne : stBid ≠ pbufBid)
    (hs0 : StructAt tags m stBid 0 internalStateSchema true FieldVals.empty)
    (hpb : Sem.readVal tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0))
    (hpend : Sem.readVal tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)))
    (hbb : Sem.readVal tags m stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf))
    (hbv : Sem.readVal tags m stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int))))
    (hpblk : ∃ blk, m.blocks pbufBid = some blk ∧ blk.perm = .rw ∧ pbsz ≤ blk.size)
    (hple : pend ≤ pbsz) (hbvLe : biValid ≤ 16) :
    BitStreamHeap tags m os m os stBid pbufBid pbsz pend pend biBuf biValid [] := by
  rcases hpblk with ⟨blk, hmb, hrw, hsz⟩
  have hlt := blk.sizeLt; rw [ptrDiffLimit_val] at hlt
  have hs1 := hs0.withField (fld := "pending_buf") (by trees_schema_field_tac) (by simpa using hpb)
  have hs2 := hs1.withField (fld := "pending") (by trees_schema_field_tac) (by simpa using hpend)
  have hs3 := hs2.withField (fld := "bi_buf") (by trees_schema_field_tac) (by simpa using hbb)
  have hs4 := hs3.withField (fld := "bi_valid") (by trees_schema_field_tac) (by simpa using hbv)
  refine ⟨hne, ?_, hs4, fun s0 s1 h0 h1 _ _ => by rw [h0] at h1; cases h1; rfl,
    ⟨blk, hmb, hrw, hsz, fun _ h1 h2 => by omega⟩, Nat.le_refl _, hple, by omega, hbvLe⟩
  simp only [↓reduceIte]
  exact (LocalEffect.refl m os).mono
    (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
    (fun _ h => False.elim (touchesBlock_nil _ h))
    (fun _ h => h) (fun _ h => h)

theorem BitStreamHeap.eff_blocks {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String}
    (sh : BitStreamHeap tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt) :
    LocalEffect mInit m osInit os []
      (fun b => b = stBid ∨ (pend0 < pend ∧ b = pbufBid))
      (fun _ => False) (fun _ => False) := by
  by_cases hpeq : pend0 = pend
  · have he := sh.eff
    simp only [hpeq, ↓reduceIte] at he
    exact he.range_to_block1.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => Or.inl h) (fun _ h => h)
  · have he := sh.eff
    simp only [hpeq, ↓reduceIte] at he
    have hlt : pend0 < pend := Nat.lt_of_le_of_ne sh.pendMono hpeq
    rcases he with ⟨hn, hos, hp, hm, hfr, hal⟩
    refine ⟨hn, hos, ?_, ?_, hfr, hal⟩
    · intro x hs _ hnm hnf
      refine hp x hs ?_ id hnf
      rintro ⟨r, hr, hrb⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hnm (Or.inl hrb.symm)
      · exact hnm (Or.inr ⟨hlt, hrb.symm⟩)
    · intro x blk hb htm hnf
      rcases htm with ht | (rfl | ⟨_, rfl⟩)
      · exact False.elim (touchesBlock_nil x ht)
      · obtain ⟨blk', hb', hmeta, _⟩ := hm x blk hb
          (Or.inl ⟨(x, 0, 5968), .head _, rfl⟩) hnf
        exact ⟨blk', hb', hmeta, fun hne => False.elim (hne (Or.inl rfl))⟩
      · obtain ⟨blk', hb', hmeta, _⟩ := hm x blk hb
          (Or.inl ⟨(x, pend0, pend), .tail _ (.head _), rfl⟩) hnf
        exact ⟨blk', hb', hmeta, fun hne => False.elim (hne (Or.inr ⟨hlt, rfl⟩))⟩

theorem BitStreamHeap.eff_blocks_both {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String}
    (sh : BitStreamHeap tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt) :
    LocalEffect mInit m osInit os []
      (fun b => b = stBid ∨ b = pbufBid) (fun _ => False) (fun _ => False) :=
  sh.eff_blocks.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h.imp id (·.2)) (fun _ h => h)

theorem BitStreamHeap.stBlk_meta {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String}
    (sh : BitStreamHeap tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    {sblk0 : Block} (hs0 : mInit.blocks stBid = some sblk0) :
    ∃ sblk, m.blocks stBid = some sblk ∧
      sblk.size = sblk0.size ∧ sblk.align = sblk0.align ∧ sblk.perm = sblk0.perm ∧
      sblk.kind = sblk0.kind ∧ sblk.baseAddr = sblk0.baseAddr := by
  obtain ⟨sblk, hs, hmeta, _⟩ := sh.eff_blocks_both.2.2.2.1 stBid sblk0 hs0 (Or.inr (Or.inl rfl)) id
  exact ⟨sblk, hs, hmeta⟩

theorem BitStreamHeap.readVal_st_unchanged_range {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {off : Int64} {ty : CTy}
    (sh : BitStreamHeap tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    {sblk0 : Block} (hs0 : mInit.blocks stBid = some sblk0)
    (hout : ∀ i < sizeofTy tags ty, OutsideStFields writtenSt (off.toInt.toNat + i)) :
    Sem.readVal tags m stBid off ty = Sem.readVal tags mInit stBid off ty := by
  obtain ⟨sblk, hs, hsz, _, _, _, hbase⟩ := sh.stBlk_meta hs0
  exact readVal_eq_of_bytes_agree hs0 hs hsz hbase (fun i hi => sh.stBytes sblk0 sblk hs0 hs _ (hout i hi))

theorem BitStreamHeap.readField?_unchanged {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {fld : String}
    (sh : BitStreamHeap tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hcomp : StructSchemaComplete tags internalStateSchema)
    {sblk0 : Block} (hs0 : mInit.blocks stBid = some sblk0)
    (hnw : fld ∉ writtenSt) :
    readField? tags m (.ptr stBid 0) "internal_state" fld =
      readField? tags mInit (.ptr stBid 0) "internal_state" fld := by
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld p.1 p.2 hfl
    subst hname
    simp only [bind, Option.bind]
    rw [← hoff, ← hty]
    have hsz_fd := (sh.sAt.layoutOK.fieldSizesAligns fd hmem).1
    have hle_fd := (sh.sAt.layoutOK.fieldMeta hmem).2.1
    have hlt63 : (fd.off : Int) < 2 ^ 63 := by
      change fd.off + fd.sz ≤ 5968 at hle_fd; omega
    have hoff_eq : (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))).toInt = (fd.off : Int) := by
      rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
      exact int64_ofInt_toInt (by omega) hlt63
    refine sh.readVal_st_unchanged_range hs0 (fun i hi f hf hfw => ?_)
    have hne : fd.name ≠ f.name := fun heq => hnw (heq ▸ hfw)
    have hdisj := sh.sAt.layoutOK.pairwise_disjoint hmem hf hne
    rw [hsz_fd] at hi
    rw [hoff_eq]
    omega

theorem BitStreamHeap.widen_written {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {w1 w2 : List String}
    (sh : BitStreamHeap tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid w1)
    (hsub : ∀ k ∈ w1, k ∈ w2) :
    BitStreamHeap tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid w2 :=
  ⟨sh.hne, sh.eff, sh.sAt,
   fun s0 s1 h0 h1 off hout => sh.stBytes s0 s1 h0 h1 off (fun f hf hfw => hout f hf (hsub _ hfw)),
   sh.pbufBlk, sh.pendMono, sh.pendLe, sh.pbszLt, sh.bvLe⟩

theorem BitStreamHeap.libGlobalsOk {prog : Prog} {gEnv : Env} {m0 mInit m : Mem} {os0 osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String}
    (sh : BitStreamHeap prog.tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hlib : LibGlobalsOk prog gEnv m0 os0 mInit osInit) :
    LibGlobalsOk prog gEnv m0 os0 m os := by
  refine LocalEffect.to_libGlobalsOk hlib sh.eff_blocks_both (fun x hm0x hne => ⟨fun ht => touchesBlock_nil x ht, ?_, id⟩)
  rintro (rfl | rfl)
  · rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlib.2.1.1 x blk0 hblk0 hne
    have hinit := (hlib.2.2.roGlobals x hm0x hne).trans hblk0
    rcases sh.sAt.cell with ⟨sblk, hsblk, hrw, _⟩
    obtain ⟨blk', hb', hmeta, _⟩ := sh.eff_blocks_both.2.2.2.1 x blk0 hinit (Or.inr (Or.inl rfl)) id
    rw [hsblk] at hb'; cases hb'
    have hp := hmeta.2.2.1; rw [hrw rfl, hro0.1] at hp; cases hp
  · rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlib.2.1.1 x blk0 hblk0 hne
    have hinit := (hlib.2.2.roGlobals x hm0x hne).trans hblk0
    rcases sh.pbufBlk with ⟨pblk, hpblk, hrw, _⟩
    obtain ⟨blk', hb', hmeta, _⟩ := sh.eff_blocks_both.2.2.2.1 x blk0 hinit (Or.inr (Or.inr rfl)) id
    rw [hpblk] at hb'; cases hb'
    have hp := hmeta.2.2.1; rw [hrw, hro0.1] at hp; cases hp

theorem BitStreamHeap.step_stField {tags : TypeEnv} {mInit m m' : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf biBuf' : BV16}
    {biValid biValid' : Nat} {writtenSt : List String} {fld : String} {fd : FieldDesc}
    (sh : BitStreamHeap tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hf : internalStateSchema.field? fld = some fd)
    (hmut : MemMutRange m m' stBid fd.off (fd.off + fd.sz))
    (hs' : StructAt tags m' stBid 0 internalStateSchema true
      ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf')).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid' : Int)))))
    (hbv' : biValid' ≤ 16) :
    BitStreamHeap tags mInit osInit m' os stBid pbufBid pbsz pend0 pend biBuf' biValid' (fld :: writtenSt) := by
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  obtain ⟨_, hle_sz, _, _⟩ := sh.sAt.layoutOK.fieldMeta hmem_fd
  change fd.off + fd.sz ≤ 5968 at hle_sz
  rcases sh.sAt.blk_some with ⟨sblk, hsblk⟩
  have hpbuf_eq : m'.blocks pbufBid = m.blocks pbufBid := hmut.2.1 pbufBid sh.hne.symm
  refine ⟨sh.hne, ?_, hs', ?_, ?_, sh.pendMono, sh.pendLe, sh.pbszLt, hbv'⟩
  · by_cases hpeq : pend0 = pend
    · have he := sh.eff; simp only [hpeq, ↓reduceIte] at he ⊢
      exact he.step_memMutRange_gen hmut (by simp [hsblk]) (Or.inr ⟨⟨(stBid, 0, 5968), .head _, rfl⟩,
        fun i h1 h2 => ⟨(stBid, 0, 5968), .head _, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
    · have he := sh.eff; simp only [hpeq, ↓reduceIte] at he ⊢
      exact he.step_memMutRange_gen hmut (by simp [hsblk]) (Or.inr ⟨⟨(stBid, 0, 5968), .head _, rfl⟩,
        fun i h1 h2 => ⟨(stBid, 0, 5968), .head _, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
  · intro s0 s1 h0 h1 off hout
    obtain ⟨sblk', hs', _, hbytes⟩ := hmut.2.2 sblk hsblk
    rw [hs'] at h1; cases h1
    have hnot_fd : ¬ (fd.off ≤ off ∧ off < fd.off + fd.sz) :=
      hout fd hmem_fd (by rw [hname_fd]; exact .head _)
    rw [hbytes off (by omega)]
    exact sh.stBytes s0 sblk h0 hsblk off (fun f hf hfw => hout f hf (.tail _ hfw))
  · rcases sh.pbufBlk with ⟨blk, hb, hrw, hsz, hcon⟩
    exact ⟨blk, hpbuf_eq.trans hb, hrw, hsz, hcon⟩

theorem BitStreamHeap.step_put_byte_raw {tags : TypeEnv} {mInit m m1 m2 : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {u : UInt8}
    (sh : BitStreamHeap tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hlt : pend < pbsz)
    (hmut1 : MemMutRange m m1 stBid 40 48)
    (hs1 : StructAt tags m1 stBid 0 internalStateSchema true
      ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits (pend + 1)))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))))
    (hwb2 : m1.writeBytes pbufBid (Int64.ofInt pend) [.byte u] = some m2) :
    BitStreamHeap tags mInit osInit m2 os stBid pbufBid pbsz pend0 (pend + 1) biBuf biValid ("pending" :: writtenSt) := by
  have hpbuf1 : m1.blocks pbufBid = m.blocks pbufBid := hmut1.2.1 pbufBid sh.hne.symm
  rcases sh.pbufBlk with ⟨pblk, hpblk, hprw, hpsz, hpcon⟩
  have hpblk1 : m1.blocks pbufBid = some pblk := hpbuf1.trans hpblk
  have hst2 : m2.blocks stBid = m1.blocks stBid := writeBytes_blocks_ne hwb2 sh.hne
  have hoff : (Int64.ofInt (pend : Int)).toInt = (pend : Int) :=
    int64_ofInt_toInt (by omega) (by have := sh.pbszLt; omega)
  obtain ⟨hnb2, hne2, _, blk0_w, blk'_w, hb0_w, _, _, hb'_w, hwa⟩ := writeBytes_spec hwb2
  rw [hpblk1, Option.some.injEq] at hb0_w; subst blk0_w
  have hmut2 : MemMutRange m1 m2 pbufBid pend (pend + 1) := by
    refine ⟨by rw [hnb2]; exact Nat.le_refl _, hne2, fun blk0 hb0 => ?_⟩
    rw [hpblk1, Option.some.injEq] at hb0; subst blk0
    refine ⟨blk'_w, hb'_w, hwa.1, fun i hout => ?_⟩
    have hbw := hwa.2 i
    have hnot : ¬ ((Int64.ofInt (pend : Int)).toInt.toNat ≤ i ∧
        i < (Int64.ofInt (pend : Int)).toInt.toNat + ([MemByte.byte u] : List MemByte).length) := by
      simp only [hoff, Int.toNat_natCast, List.length_singleton]; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hbw
    exact hbw
  have hpend_ne : pend0 ≠ pend + 1 := by have := sh.pendMono; omega
  have heff0 : LocalEffect mInit m osInit os [(stBid, 0, 5968), (pbufBid, pend0, pend + 1)]
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    by_cases hpeq : pend0 = pend
    · have he := sh.eff; simp only [hpeq, ↓reduceIte] at he
      exact he.mono
        (fun x i hin => by
          rcases hin with ⟨r, hr, hrb, h1, h2⟩
          simp only [List.mem_singleton] at hr; subst hr
          exact ⟨(stBid, 0, 5968), .head _, hrb, h1, h2⟩)
        (fun x ht => by
          rcases ht with ⟨r, hr, hrb⟩
          simp only [List.mem_singleton] at hr; subst hr
          exact ⟨(stBid, 0, 5968), .head _, hrb⟩)
        (fun _ h => h) (fun _ h => h)
    · have he := sh.eff; simp only [hpeq, ↓reduceIte] at he
      exact he.mono
        (fun x i hin => by
          rcases hin with ⟨r, hr, hrb, h1, h2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨(stBid, 0, 5968), .head _, hrb, h1, h2⟩
          · exact ⟨(pbufBid, pend0, pend + 1), .tail _ (.head _), hrb, h1, by dsimp only at h2 ⊢; omega⟩)
        (fun x ht => by
          rcases ht with ⟨r, hr, hrb⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨(stBid, 0, 5968), .head _, hrb⟩
          · exact ⟨(pbufBid, pend0, pend + 1), .tail _ (.head _), hrb⟩)
        (fun _ h => h) (fun _ h => h)
  rcases sh.sAt.blk_some with ⟨sblk, hsblk⟩
  have heff1 : LocalEffect mInit m1 osInit os [(stBid, 0, 5968), (pbufBid, pend0, pend + 1)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    heff0.step_memMutRange_gen hmut1 (by simp [hsblk]) (Or.inr ⟨⟨(stBid, 0, 5968), .head _, rfl⟩,
      fun i h1 h2 => ⟨(stBid, 0, 5968), .head _, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
  have heff2 : LocalEffect mInit m2 osInit os [(stBid, 0, 5968), (pbufBid, pend0, pend + 1)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    heff1.step_memMutRange_gen hmut2 (by rw [hpblk1]; rfl) (Or.inr ⟨⟨(pbufBid, pend0, pend + 1), .tail _ (.head _), rfl⟩,
      fun i h1 h2 => ⟨(pbufBid, pend0, pend + 1), .tail _ (.head _), rfl,
        by dsimp only; have := sh.pendMono; omega, by dsimp only; omega⟩⟩)
  refine ⟨sh.hne, by rw [ite_eq_right_of_eq_false _ _ (eq_false hpend_ne)]; exact heff2, hs1.of_blocks_eq hst2, ?_, ?_,
    by have := sh.pendMono; omega, by omega, sh.pbszLt, sh.bvLe⟩
  · intro s0 s2 h0 h2 off hout
    rw [hst2] at h2
    obtain ⟨sblk1, hs1b, _, hbytes1⟩ := hmut1.2.2 sblk hsblk
    rw [hs1b] at h2; cases h2
    have hfd_mem : (⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩ : FieldDesc) ∈ internalStateSchema.fields :=
      (StructSchema.field?_mem (by trees_schema_field_tac : internalStateSchema.field? "pending" = some _)).1
    have hnot_p : ¬ (40 ≤ off ∧ off < 48) := hout _ hfd_mem (.head _)
    rw [hbytes1 off (by omega)]
    exact sh.stBytes s0 sblk h0 hsblk off (fun f hf hfw => hout f hf (.tail _ hfw))
  · refine ⟨blk'_w, hb'_w, hwa.1.2.2.1.trans hprw, hwa.1.1 ▸ hpsz, fun i hi1 hi2 => ?_⟩
    by_cases hieq : i = pend
    · subst hieq
      refine ⟨u, ?_⟩
      have hbw := hwa.2 i
      simp only [hoff, Int.toNat_natCast, List.length_singleton, Nat.le_refl, Nat.lt_succ_self,
        and_self, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hbw
      exact hbw
    · have hbw := hwa.2 i
      have hnot : ¬ (pend ≤ i ∧ i < pend + 1) := by omega
      simp only [hoff, Int.toNat_natCast, List.length_singleton, hnot, ↓reduceIte] at hbw
      rw [hbw]
      exact hpcon i hi1 (by omega)

/-- Step the `put_byte(s, valExpr)` statement block against a `BitStreamHeap`. -/
theorem BitStreamHeap.vc_put_byte
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState}
    {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String} {valExpr : CExpr}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hlt : pend < pbsz)
    (hval : ∀ m1,
      MemMutRange s.mem m1 stBid 40 48 →
      StructAt prog.tags m1 stBid 0 internalStateSchema true
        ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
          "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits (pend + 1)))).set
          "bi_buf" (.int .u16 biBuf)).set
          "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))) →
      vcExprR prog cfg contracts baseEnv { s with mem := m1 } [] [(stBid, Int64.ofInt 40, 8)] valExpr
        fun rv _ s2 _ mh2 =>
          s2 = { s with mem := m1 } ∧
          (∀ p ∈ mh2, p.1 ≠ pbufBid) ∧
          ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv)
    (hk : ∀ m2,
      BitStreamHeap prog.tags mInit osInit m2 s.os stBid pbufBid pbsz pend0 (pend + 1) biBuf biValid
        ("pending" :: writtenSt) →
      k.normal { s with mem := m2 }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.block [.expr (.assign .eq
        (.index (.arrow (.var sVar) "pending_buf")
          (.incDec .postInc (.arrow (.var sVar) "pending")))
        (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8))) valExpr))]) := by
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL
  have hbufTy := s.exprType_reg_arrow baseEnv prog.fnProtos hsVar rfl
    (sh.sAt.layoutOK.fieldLayout?_some (sty := .typedef "deflate_state" (.structTy "internal_state"))
      rfl fd_pending_buf)
  have hbufBound : Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos
      (.arrow (.var sVar) "pending_buf") = .allocation := by
    simp [Sem.subscriptBound, Sem.needsSubscriptBound, hbufTy, CTy.unqual]
  -- 1. `s->pending_buf`
  refine vcExprR_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl sh.sAt
    (fld := "pending_buf") (fd := ⟨"pending_buf", 16, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (by trees_schema_field_tac) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  -- 2. `s->pending++`
  rw [vcExprR_incDec_arrow_mk]
  unfold vcExprL vcExprR
  rw [hsVar]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  have hfl_p : fieldLayout? prog.tags (.structTy "internal_state") "pending" =
      some (40, .typedef "ulg" (.int .u64)) :=
    sh.sAt.layoutOK.fieldLayoutSome ⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩
      (StructSchema.field?_mem (by trees_schema_field_tac : internalStateSchema.field? "pending" = some _)).1
  rw [← fieldLayout?_unqual]; dsimp only [CTy.unqual]; rw [hfl_p]
  dsimp only [vcIncDecPlaceFinish]
  rcases sh.sAt.blk_some with ⟨sblk, hsblk⟩
  have hrd_p : Sem.readVal prog.tags s.mem stBid (Int64.ofInt ((0 : Int64).toInt + (40 : Nat)))
      (.typedef "ulg" (.int .u64)) = some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) :=
    sh.sAt.readField (fld := "pending") (by trees_schema_field_tac) (by vc_field_vals_tac)
  refine ⟨⟨sblk, hsblk⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrd_p]
  dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.usualArith .u64 .i32 = .u64 from rfl]
  dsimp only [IntKind.signed, valIntNum]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun hf => False.elim hf, ?_⟩
  have hadd_eq : BitVec.ofInt IntKind.u64.bits (BitVec.ofNat IntKind.u64.bits pend).toNat +
      BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt = BitVec.ofNat IntKind.u64.bits (pend + 1) := by
    have hlt64 : pend < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
    have h1 : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = 1 := by decide
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h1]
    simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  rw [hadd_eq]
  obtain ⟨m1, hwr1, hs1_raw, hmut1_raw⟩ :=
    sh.sAt.writeField_some fd_pending (by decide)
      (v := .int .u64 (BitVec.ofNat IntKind.u64.bits (pend + 1))) ⟨BitVec.ofNat IntKind.u64.bits (pend + 1), rfl⟩
  have hwr1' : Sem.writeVal s.mem stBid (Int64.ofInt ((0 : Int64).toInt + (40 : Nat)))
      (.typedef "ulg" (.int .u64)) (.int .u64 (BitVec.ofNat IntKind.u64.bits (pend + 1))) = some m1 := hwr1
  rw [hwr1']
  have hmut1 : MemMutRange s.mem m1 stBid 40 48 := by simpa [bv_toInt_zero] using hmut1_raw
  have hs1 : StructAt prog.tags m1 stBid 0 internalStateSchema true
      ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits (pend + 1)))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))) :=
    hs1_raw.congr_vals (fun f v _ hv => by
      dsimp only [FieldVals.set] at hv ⊢
      by_cases h1 : f.name = "bi_valid"
      · rw [h1] at hv ⊢; exact hv
      · simp only [beq_iff_eq, h1, ↓reduceIte] at hv ⊢
        by_cases h2 : f.name = "bi_buf"
        · rw [h2] at hv ⊢; exact hv
        · simp only [h2, ↓reduceIte] at hv ⊢
          by_cases h3 : f.name = "pending"
          · rw [h3] at hv ⊢; exact hv
          · simp only [h3, ↓reduceIte] at hv ⊢; exact hv)
  have hpend_lt64 : pend < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
  have hvalAs : Sem.valAsInt? (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) = some (.u64, (pend : Int)) := by
    simp [Sem.valAsInt?, IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt hpend_lt64]
  dsimp only [CTy.unqual]
  rw [hvalAs]
  -- 3. Pointer arithmetic `pbufBid + pend`
  rcases sh.pbufBlk with ⟨pblk, hpblk, hprw, hpsz, _⟩
  have hpblk1 : m1.blocks pbufBid = some pblk := (hmut1.2.1 pbufBid sh.hne.symm).trans hpblk
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags m1 (.ptr pbufBid 0)
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (pend : Int) =
      some (.ptr pbufBid (Int64.ofInt pend)) := by
    unfold Sem.evalPtrAdd
    by_cases hz : ((pend : Int) == 0 && cfg.allowAddZeroAny) = true
    · simp only [hz, ↓reduceIte]
      have hp0 : pend = 0 := by simp at hz; omega
      subst hp0; rfl
    · have hzf : ((pend : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte, hpblk1, sizeofTy_typedef, sizeofTy_int,
        IntKind.bytes, IntKind.bits, bind, Option.bind, guard, pure, Pure.pure]
      rw [show (Int64.toInt 0 : Int) = 0 from rfl, Int.zero_add,
        show max (1 : Int) ((8 / 8 : Nat) : Int) = 1 from by decide, Int.mul_one]
      have h1 : (0 : Int) ≤ (pend : Int) := by omega
      have h2 : (pend : Int) ≤ (pblk.size : Int) := by omega
      simp [h1, h2]
  dsimp only [bind, Option.bind]
  rw [hbufBound, Sem.evalSubscript_allocation, hptrAdd]
  dsimp only
  -- 4. Evaluate `(Bytef)(valExpr)`
  rw [vcExprR_cast_mk]
  have hsz_u64 : sizeofTy prog.tags (.typedef "ulg" (.int .u64)) = 8 := by
    simp only [sizeofTy_typedef, sizeofTy_int]; rfl
  have hoff40 : Int64.ofInt ((0 : Int64).toInt + (40 : Nat)) = Int64.ofInt 40 := rfl
  rw [hsz_u64, hoff40]
  refine vcExprR_mono ?_ (hval m1 hmut1 hs1)
  rintro rv rty s2 mv2 mh2 ⟨rfl, hmh2, ik, bv, rfl⟩
  dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?,
    Sem.ofIntCast, valIntNum, vcAssignPlaceFinish]
  refine ⟨⟨pblk, hpblk1⟩, fun p hp => Or.inl (hmh2 p hp), ?_⟩
  dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
    Sem.valAsInt?, Sem.ofIntCast, valIntNum]
  simp only [show IntKind.u8.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
  let bv8 : BV8 := BitVec.ofInt IntKind.u8.bits (BitVec.ofInt IntKind.u8.bits (if ik.signed then bv.toInt else (bv.toNat : Int))).toNat
  refine ⟨⟨bv8, rfl⟩, ?_⟩
  have hoff_p : (Int64.ofInt (pend : Int)).toInt = (pend : Int) :=
    int64_ofInt_toInt (by omega) (by have := sh.pbszLt; omega)
  have hin_p : Mem.inBounds pblk (Int64.ofInt pend) 1 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hoff_p, Int.toNat_natCast]; omega⟩
  have hal_p : Mem.isAligned pblk (Int64.ofInt pend) 1 = true :=
    isAligned_iff.mpr ⟨by rw [hoff_p]; omega, by decide, Nat.mod_one _⟩
  obtain ⟨m2, hwb2⟩ := writeBytes_eq_some hpblk1 hprw (bs := [.byte (UInt8.ofBitVec bv8)]) (by simpa using hin_p)
  have hwr2 : Sem.writeVal m1 pbufBid (Int64.ofInt pend)
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (.int .u8 bv8) = some m2 := by
    have henc : Mem.encodeInt .u8 bv8 = [.byte (UInt8.ofBitVec bv8)] := by
      have hlt : bv8.toNat < 256 := by simpa [IntKind.bits] using bv8.isLt
      change [MemByte.byte (UInt8.ofNat ((bv8.toNat >>> (8 * 0)) % 256))] = [.byte (UInt8.ofBitVec bv8)]
      rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt]
      apply congrArg (fun x => [MemByte.byte x])
      apply UInt8.eq_of_toBitVec_eq
      change BitVec.ofNat 8 bv8.toNat = bv8
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt)
    have hbv8_ofInt : BitVec.ofInt IntKind.u8.bits (bv8.toNat : Int) = bv8 := by
      have hlt : bv8.toNat < 256 := by simpa [IntKind.bits] using bv8.isLt
      rw [BitVec.ofInt_natCast]
      exact BitVec.eq_of_toNat_eq (by simp only [IntKind.bits, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt)
    unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, CTy.unqual, CTy.intKind?, hpblk1,
      show IntKind.u8.align = 1 from rfl, hal_p, Sem.valAsInt?, IntKind.signed,
      Bool.false_eq_true, ↓reduceIte, hbv8_ofInt, guard_true, bind, Option.bind, henc]
    exact hwb2
  have hwr2' : Sem.writeVal m1 pbufBid (Int64.ofInt pend)
      (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
      (.int .u8 (BitVec.ofInt IntKind.u8.bits
        (BitVec.ofInt IntKind.u8.bits (if ik.signed then bv.toInt else (bv.toNat : Int))).toNat)) = some m2 := hwr2
  rw [hwr2']
  dsimp only [SymState.exitBlock]
  simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  exact hk m2 (sh.step_put_byte_raw hlt hmut1 hs1 hwb2)

/-- Step the `put_short(s, wExpr)` statement block against a `BitStreamHeap`.
Works for `put_short(s, s->bi_buf)`, `put_short(s, (ush)stored_len)`, and `put_short(s, (ush)~stored_len)`. -/
theorem BitStreamHeap.vc_put_short
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState}
    {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String} {wExpr : CExpr}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hlt : pend + 2 ≤ pbsz)
    (hw : ∀ (pCur : Nat) (mCur : Mem),
      StructAt prog.tags mCur stBid 0 internalStateSchema true
        ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
          "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pCur))).set
          "bi_buf" (.int .u16 biBuf)).set
          "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))) →
      vcExprR prog cfg contracts baseEnv { s with mem := mCur } [] [(stBid, Int64.ofInt 40, 8)] wExpr
        fun rv rty s2 _ mh2 =>
          s2 = { s with mem := mCur } ∧
          (∀ p ∈ mh2, p.1 ≠ pbufBid) ∧
          ∃ (ik : IntKind) (bv : BitVec ik.bits), rty.unqual = .int ik ∧ rv = .int ik bv)
    (hk : ∀ m2,
      BitStreamHeap prog.tags mInit osInit m2 s.os stBid pbufBid pbsz pend0 (pend + 2) biBuf biValid
        ("pending" :: writtenSt) →
      k.normal { s with mem := m2 }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.block [
        .block [.expr (.assign .eq
          (.index (.arrow (.var sVar) "pending_buf")
            (.incDec .postInc (.arrow (.var sVar) "pending")))
          (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
            (.paren (.paren (.cast (.typedef "uch" (.int .u8))
              (.paren (.binary .bitAnd (.paren wExpr)
                (.lit 255 .i32 .none .hex none))))))))],
        .block [.expr (.assign .eq
          (.index (.arrow (.var sVar) "pending_buf")
            (.incDec .postInc (.arrow (.var sVar) "pending")))
          (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
            (.paren (.paren (.cast (.typedef "uch" (.int .u8))
              (.paren (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.paren wExpr))
                (.lit 8 .i32 .none .dec none))))))))]]) := by
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine sh.vc_put_byte hsVar (by omega) (fun m1 _ hs1 => ?_) (fun m1 sh1 => ?_)
  · rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk]
    refine vcExprR_mono ?_ (hw (pend + 1) m1 hs1)
    rintro rv rty s2 mv2 mh2 ⟨rfl, hmh2, ik, bv, hrty, rfl⟩
    rw [vcExprR_lit_mk]
    unfold vcBinary vcIntBinOp
    have hdk : rty.intKind? = some ik := by simp [CTy.intKind?, hrty]
    rw [hdk]
    dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    refine ⟨trivial, ?_⟩
    simp only [vcCast, vcPureCast?, valIntNum, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hmh2, .u8, _, rfl⟩
  · dsimp only
    rw [vcStmtListGen_singleton_mk]
    refine sh1.vc_put_byte hsVar (by omega) (fun m2 _ hs2 => ?_) (fun m2 sh2 => ?_)
    · rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk,
        vcExprR_cast_mk, vcExprR_paren_mk]
      refine vcExprR_mono ?_ (hw (pend + 1 + 1) m2 hs2)
      rintro rv rty s2 mv2 mh2 ⟨rfl, hmh2, ik, bv, _, rfl⟩
      simp only [vcCast, vcPureCast?, valIntNum, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast,
        Bool.false_eq_true, ↓reduceIte]
      unfold vcExprR vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
      dsimp only [IntKind.promote, IntKind.signed, IntKind.bits, valIntNum]
      refine ⟨⟨by decide, by decide⟩, ?_⟩
      exact ⟨rfl, hmh2, .u8, _, rfl⟩
    · dsimp only [SymState.exitBlock]
      simp only [Nat.sub_self, List.drop_zero]
      exact hk m2 (sh2.widen_written (fun w hw => by simp at hw ⊢; exact hw))

/-- Convenience specialization of `vc_put_short` to `put_short(s, s->bi_buf)`. -/
theorem BitStreamHeap.vc_put_short_bi_buf
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState}
    {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hlt : pend + 2 ≤ pbsz)
    (hk : ∀ m2,
      BitStreamHeap prog.tags mInit osInit m2 s.os stBid pbufBid pbsz pend0 (pend + 2) biBuf biValid
        ("pending" :: writtenSt) →
      k.normal { s with mem := m2 }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.block [
        .block [.expr (.assign .eq
          (.index (.arrow (.var sVar) "pending_buf")
            (.incDec .postInc (.arrow (.var sVar) "pending")))
          (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
            (.paren (.paren (.cast (.typedef "uch" (.int .u8))
              (.paren (.binary .bitAnd (.paren (.arrow (.var sVar) "bi_buf"))
                (.lit 255 .i32 .none .hex none))))))))],
        .block [.expr (.assign .eq
          (.index (.arrow (.var sVar) "pending_buf")
            (.incDec .postInc (.arrow (.var sVar) "pending")))
          (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
            (.paren (.paren (.cast (.typedef "uch" (.int .u8))
              (.paren (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.paren (.arrow (.var sVar) "bi_buf")))
                (.lit 8 .i32 .none .dec none))))))))]]) := by
  refine sh.vc_put_short hsVar hlt (fun _ _ hsCur => ?_) hk
  refine vcExprR_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl hsCur
    fd_bi_buf (by decide)
    (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; right
      dsimp only; rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
      rw [int64_ofInt_toInt (by omega) (by omega), int64_ofInt_toInt (by omega) (by omega)]; omega)
    (by vc_field_vals_tac) ?_
  exact ⟨rfl, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact sh.hne, .u16, biBuf, rfl, rfl⟩

private theorem bitStream_fields_ok :
    internalStateSchema.fields.all (fun f =>
      !(f.name == "bi_buf" || f.name == "bi_valid" || f.name == "bi_used" || f.name == "pending") ||
      (decide (40 ≤ f.off) && decide (f.off + f.sz ≤ 48)) ||
      (decide (5936 ≤ f.off) && decide (f.off + f.sz ≤ 5948))) = true := rfl

theorem outsideStFields_of_bitStream {w : List String} {off : Nat}
    (hw : ∀ nm ∈ w, nm ∈ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String))
    (h1 : ¬ (40 ≤ off ∧ off < 48))
    (h2 : ¬ (5936 ≤ off ∧ off < 5948)) :
    OutsideStFields w off := by
  intro f hf hfw
  have hmem := hw f.name hfw
  have hall := List.all_eq_true.mp bitStream_fields_ok f hf
  have hmatch : (f.name == "bi_buf" || f.name == "bi_valid" || f.name == "bi_used" || f.name == "pending") = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h <;> simp [h]
  simp only [hmatch, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  rcases hall with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega

private theorem structAt_bs_set_bi_buf {tags : TypeEnv} {m : Mem} {stBid pbufBid : BlockId}
    {pend : Nat} {biBuf biBuf' : BV16} {biValid : Nat}
    (hs : StructAt tags m stBid 0 internalStateSchema true
      (((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))).set
        "bi_buf" (.int .u16 biBuf'))) :
    StructAt tags m stBid 0 internalStateSchema true
      ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf')).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))) :=
  hs.congr_vals (fun f v _ hv => by
    dsimp only [FieldVals.set] at hv ⊢
    by_cases h1 : f.name = "bi_valid"
    · rw [h1] at hv ⊢; exact hv
    · simp only [beq_iff_eq, h1, ↓reduceIte] at hv ⊢
      by_cases h2 : f.name = "bi_buf"
      · rw [h2] at hv ⊢; exact hv
      · simp only [h2, ↓reduceIte] at hv ⊢; exact hv)

private theorem structAt_bs_set_bi_valid {tags : TypeEnv} {m : Mem} {stBid pbufBid : BlockId}
    {pend : Nat} {biBuf : BV16} {biValid biValid' : Nat}
    (hs : StructAt tags m stBid 0 internalStateSchema true
      (((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid' : Int))))) :
    StructAt tags m stBid 0 internalStateSchema true
      ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid' : Int)))) :=
  hs.congr_vals (fun f v _ hv => by
    dsimp only [FieldVals.set] at hv ⊢
    by_cases h1 : f.name = "bi_valid"
    · rw [h1] at hv ⊢; exact hv
    · simp only [beq_iff_eq, h1, ↓reduceIte] at hv ⊢; exact hv)

private theorem structAt_bs_set_bi_used {tags : TypeEnv} {m : Mem} {stBid pbufBid : BlockId}
    {pend : Nat} {biBuf : BV16} {biValid : Nat} {bu : BV32}
    (hs : StructAt tags m stBid 0 internalStateSchema true
      (((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))).set
        "bi_used" (.int .i32 bu))) :
    StructAt tags m stBid 0 internalStateSchema true
      ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))) :=
  hs.congr_vals (fun f v _ hv => by
    dsimp only [FieldVals.set] at hv ⊢
    by_cases h1 : f.name = "bi_used"
    · rw [h1] at hv; cases hv
    · simp only [beq_iff_eq, h1, ↓reduceIte] at hv ⊢; exact hv)

/-- Step `s->bi_buf = rhs;` against a `BitStreamHeap`. -/
theorem BitStreamHeap.vc_write_bi_buf
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String} {rhs : CExpr}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv _ s2 _ mh2 =>
      s2 = s ∧ mh2 = [] ∧ ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv)
    (hk : ∀ (m' : Mem) (biBuf' : BV16),
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend biBuf' biValid
        ("bi_buf" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .eq (.arrow (.var sVar) "bi_buf") rhs)) := by
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_buf (by decide) ?_
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s2 mv2 mh2 ⟨rfl, rfl, ik, bv, rfl⟩
  refine sh.sAt.vc_write_match fd_bi_buf (by decide) (fun _ hp => by cases hp) ?_
  dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast]
  let biBuf' : BV16 := BitVec.ofInt IntKind.u16.bits (if ik.signed then bv.toInt else (bv.toNat : Int))
  refine ⟨⟨biBuf', rfl⟩, fun m' _ hs' hmut' => ?_⟩
  exact hk m' biBuf' (sh.step_stField fd_bi_buf (by simpa [bv_toInt_zero] using hmut')
    (structAt_bs_set_bi_buf hs') sh.bvLe)

/-- Step `s->bi_valid = rhs;` against a `BitStreamHeap`. -/
theorem BitStreamHeap.vc_write_bi_valid
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid biValid' : Nat}
    {writtenSt : List String} {sVar : String} {rhs : CExpr}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hbv' : biValid' ≤ 16)
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv _ s2 _ mh2 =>
      s2 = s ∧ mh2 = [] ∧ rv = .int .i32 (BitVec.ofInt IntKind.i32.bits (biValid' : Int)))
    (hk : ∀ m' : Mem,
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend biBuf biValid'
        ("bi_valid" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .eq (.arrow (.var sVar) "bi_valid") rhs)) := by
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_valid (by decide) ?_
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s2 mv2 mh2 ⟨rfl, rfl, rfl⟩
  refine sh.sAt.vc_write_match fd_bi_valid (by decide) (fun _ hp => by cases hp) ?_
  dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?,
    Sem.ofIntCast, valIntNum]
  simp only [IntKind.signed, ↓reduceIte]
  have hcast : (BitVec.ofInt IntKind.i32.bits (biValid' : Int)).toInt = (biValid' : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hcast]
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut' => ?_⟩
  exact hk m' (sh.step_stField fd_bi_valid (by simpa [bv_toInt_zero] using hmut')
    (structAt_bs_set_bi_valid hs') hbv')

/-- Step `s->bi_used = rhs;` against a `BitStreamHeap` (records `bi_used` read value too). -/
theorem BitStreamHeap.vc_write_bi_used
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String} {rhs : CExpr}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv _ s2 _ mh2 =>
      s2 = s ∧ mh2 = [] ∧ ∃ bv : BV32, rv = .int .i32 bv)
    (hk : ∀ (m' : Mem) (bu : BV32),
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend biBuf biValid
        ("bi_used" :: writtenSt) →
      readIntField? prog.tags m' (.ptr stBid 0) "internal_state" "bi_used" = some bu.toInt →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .eq (.arrow (.var sVar) "bi_used") rhs)) := by
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_used (by decide) ?_
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s2 mv2 mh2 ⟨rfl, rfl, bv, rfl⟩
  refine sh.sAt.vc_write_match fd_bi_used (by decide) (fun _ hp => by cases hp) ?_
  dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?,
    Sem.ofIntCast, valIntNum]
  simp only [IntKind.signed, ↓reduceIte]
  rw [BitVec.ofInt_toInt]
  refine ⟨⟨bv, rfl⟩, fun m' _ hs' hmut' => ?_⟩
  have hbu : readIntField? prog.tags m' (.ptr stBid 0) "internal_state" "bi_used" = some bv.toInt := by
    unfold readIntField?
    rw [hs'.readField?_eq rfl fd_bi_used (by vc_field_vals_tac)]
    rfl
  exact hk m' bv (sh.step_stField fd_bi_used (by simpa [bv_toInt_zero] using hmut')
    (structAt_bs_set_bi_used hs') sh.bvLe) hbu

/-- Step `s->bi_buf |= rhs;` against a `BitStreamHeap` (with `.i32` rhs). -/
theorem BitStreamHeap.vc_orEq_bi_buf
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String} {rhs : CExpr}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv rty s2 _ mh2 =>
      s2 = s ∧ mh2 = [] ∧ rty.unqual = .int .i32 ∧ ∃ bv : BV32, rv = .int .i32 bv)
    (hk : ∀ (m' : Mem) (biBuf' : BV16),
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend biBuf' biValid
        ("bi_buf" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .orEq (.arrow (.var sVar) "bi_buf") rhs)) := by
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_buf (by decide) ?_
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s2 mv2 mh2 ⟨rfl, rfl, hrty, bv, rfl⟩
  refine sh.sAt.vc_compound_write_match rfl fd_bi_buf (by decide) (by vc_field_vals_tac)
    (fun _ hp => by cases hp) ?_
  unfold vcBinary vcIntBinOp
  have hdk : rty.intKind? = some .i32 := by simp [CTy.intKind?, hrty]
  rw [hdk]
  dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  refine ⟨trivial, ?_⟩
  dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast, valIntNum]
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut' => ?_⟩
  exact hk m' _ (sh.step_stField fd_bi_buf (by simpa [bv_toInt_zero] using hmut')
    (structAt_bs_set_bi_buf hs') sh.bvLe)

/-- Step `s->bi_buf >>= 8;` against a `BitStreamHeap`. -/
theorem BitStreamHeap.vc_shrEq_bi_buf_8
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hk : ∀ (m' : Mem) (biBuf' : BV16),
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend biBuf' biValid
        ("bi_buf" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .shrEq (.arrow (.var sVar) "bi_buf") (.lit 8 .i32 .none .dec none))) := by
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_buf (by decide) ?_
  rw [vcExprR_lit_mk]
  refine sh.sAt.vc_compound_write_match rfl fd_bi_buf (by decide) (by vc_field_vals_tac)
    (fun _ hp => by cases hp) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  dsimp only [IntKind.promote, IntKind.signed, IntKind.bits, valIntNum]
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast, valIntNum]
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut' => ?_⟩
  exact hk m' _ (sh.step_stField fd_bi_buf (by simpa [bv_toInt_zero] using hmut')
    (structAt_bs_set_bi_buf hs') sh.bvLe)

/-- Step `s->bi_valid += rhs;` or `s->bi_valid -= rhs;` against a `BitStreamHeap`. -/
theorem BitStreamHeap.vc_addSubEq_bi_valid
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid biValid' : Nat}
    {writtenSt : List String} {sVar : String} {op : AssignOp} {bop : BinOp} {rhs : CExpr} {delta : Int}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hbop : Sem.assignOpToBin? op = some bop)
    (hadd : (bop = .add ∧ (biValid' : Int) = (biValid : Int) + delta) ∨
            (bop = .sub ∧ (biValid' : Int) = (biValid : Int) - delta))
    (hbv' : biValid' ≤ 16)
    (hdelta : -2147483648 ≤ delta ∧ delta ≤ 2147483647)
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv rty s2 _ mh2 =>
      s2 = s ∧ mh2 = [] ∧ rty.unqual = .int .i32 ∧ rv = .int .i32 (BitVec.ofInt IntKind.i32.bits delta))
    (hk : ∀ m' : Mem,
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend biBuf biValid'
        ("bi_valid" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign op (.arrow (.var sVar) "bi_valid") rhs)) := by
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_valid (by decide) ?_
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s2 mv2 mh2 ⟨rfl, rfl, hrty, rfl⟩
  refine sh.sAt.vc_compound_write_match hbop fd_bi_valid (by decide) (by vc_field_vals_tac)
    (fun _ hp => by cases hp) ?_
  have hbv_i : (BitVec.ofInt IntKind.i32.bits (biValid : Int)).toInt = (biValid : Int) := by
    have := sh.bvLe; simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hd_i : (BitVec.ofInt IntKind.i32.bits delta).toInt = delta := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbv'_i : (BitVec.ofInt IntKind.i32.bits (biValid' : Int)).toInt = (biValid' : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcBinary vcIntBinOp
  have hdk : rty.intKind? = some .i32 := by simp [CTy.intKind?, hrty]
  rw [hdk]
  dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
  rcases hadd with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · dsimp only [valIntNum, Sem.ofIntExact, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
    simp only [IntKind.signed, ↓reduceIte]
    rw [hbv_i, hd_i]
    have hbv_i' : (BitVec.ofInt IntKind.i32.bits (biValid : Int)).toInt = (biValid : Int) := hbv_i
    have hd_i' : (BitVec.ofInt IntKind.i32.bits delta).toInt = delta := hd_i
    rw [hbv_i', hd_i']
    have hmin : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
    have hmax : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
    rw [hmin, hmax]
    have hin : -2147483648 ≤ (biValid : Int) + delta ∧ (biValid : Int) + delta ≤ 2147483647 := by omega
    rw [decide_eq_true hin.1, decide_eq_true hin.2]
    refine ⟨fun _ => rfl, ?_⟩
    dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?,
      Sem.ofIntCast, valIntNum]
    simp only [IntKind.signed, ↓reduceIte]
    have hsum_bv : BitVec.ofInt IntKind.i32.bits (biValid : Int) + BitVec.ofInt IntKind.i32.bits delta =
        BitVec.ofInt IntKind.i32.bits (biValid' : Int) := by
      rw [← BitVec.ofInt_add, ← heq]
    rw [hsum_bv, hbv'_i]
    refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut' => ?_⟩
    exact hk m' (sh.step_stField fd_bi_valid (by simpa [bv_toInt_zero] using hmut')
      (structAt_bs_set_bi_valid hs') hbv')
  · dsimp only [valIntNum, Sem.ofIntExact, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
    simp only [IntKind.signed, ↓reduceIte]
    rw [hbv_i, hd_i]
    have hbv_i' : (BitVec.ofInt IntKind.i32.bits (biValid : Int)).toInt = (biValid : Int) := hbv_i
    have hd_i' : (BitVec.ofInt IntKind.i32.bits delta).toInt = delta := hd_i
    rw [hbv_i', hd_i']
    have hmin : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
    have hmax : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
    rw [hmin, hmax]
    have hin : -2147483648 ≤ (biValid : Int) - delta ∧ (biValid : Int) - delta ≤ 2147483647 := by omega
    rw [decide_eq_true hin.1, decide_eq_true hin.2]
    refine ⟨fun _ => rfl, ?_⟩
    dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?,
      Sem.ofIntCast, valIntNum]
    simp only [IntKind.signed, ↓reduceIte]
    have hsub_bv : BitVec.ofInt IntKind.i32.bits (biValid : Int) - BitVec.ofInt IntKind.i32.bits delta =
        BitVec.ofInt IntKind.i32.bits (biValid' : Int) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sub, hbv_i, hd_i, hbv'_i, ← heq]
      simp only [IntKind.bits]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hsub_bv, hbv'_i]
    refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut' => ?_⟩
    exact hk m' (sh.step_stField fd_bi_valid (by simpa [bv_toInt_zero] using hmut')
      (structAt_bs_set_bi_valid hs') hbv')

/-- Step the entire `send_bits(s, valExpr, lenExpr)` macro block against a `BitStreamHeap`.
Works for all 20 call sites of `send_bits` / `send_code` across `trees.c`! -/
theorem BitStreamHeap.vc_send_bits
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String} {valExpr lenExpr : CExpr} {lenVal : Nat}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hsne_len : sVar ≠ "len") (hsne_val : sVar ≠ "val")
    (hstk_len : s.stack.lookup "len" = none) (hstk_val : s.stack.lookup "val" = none)
    (hlen1 : 1 ≤ lenVal) (hlen15 : lenVal ≤ 15)
    (hcap : 16 - lenVal < biValid → pend + 2 ≤ pbsz)
    (hlen : vcExprR prog cfg contracts baseEnv s [] [] lenExpr fun rv _ s2 _ _ =>
      s2 = s ∧ ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv ∧
        (if ik.signed then bv.toInt else (bv.toNat : Int)) = (lenVal : Int))
    (hval : vcExprR prog cfg contracts baseEnv
      { s with regs := ("len", .int .i32 (BitVec.ofInt IntKind.i32.bits (lenVal : Int)), .int .i32) :: s.regs }
      [] [] valExpr fun rv _ s2 mv2 mh2 =>
        s2 = { s with regs := ("len", .int .i32 (BitVec.ofInt IntKind.i32.bits (lenVal : Int)), .int .i32) :: s.regs } ∧
        mv2 = [] ∧ mh2 = [] ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv ∧
          (BitVec.ofInt IntKind.u16.bits (if ik.signed then bv.toInt else (bv.toNat : Int))).toNat < 2 ^ 15)
    (hk : ∀ (m' : Mem) (biBuf' : BV16),
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0
        (if 16 - lenVal < biValid then pend + 2 else pend)
        biBuf'
        (if 16 - lenVal < biValid then biValid + lenVal - 16 else biValid + lenVal)
        ("bi_valid" :: "bi_buf" :: "pending" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.block [
        .decl ⟨"len", .int .i32, false, some (.expr lenExpr)⟩,
        .ifStmt
          (.binary .gt (.arrow (.var sVar) "bi_valid")
            (.binary .sub (.cast (.int .i32) (.lit 16 .i32 .none .dec none)) (.var "len")))
          (.block [
            .decl ⟨"val", .int .i32, false, some (.expr (.cast (.int .i32) valExpr))⟩,
            .expr (.assign .orEq (.arrow (.var sVar) "bi_buf")
              (.binary .shl (.cast (.typedef "ush" (.int .u16)) (.var "val")) (.arrow (.var sVar) "bi_valid"))),
            .block [
              .block [.expr (.assign .eq
                (.index (.arrow (.var sVar) "pending_buf")
                  (.incDec .postInc (.arrow (.var sVar) "pending")))
                (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
                  (.paren (.paren (.cast (.typedef "uch" (.int .u8))
                    (.paren (.binary .bitAnd (.paren (.arrow (.var sVar) "bi_buf"))
                      (.lit 255 .i32 .none .hex none))))))))],
              .block [.expr (.assign .eq
                (.index (.arrow (.var sVar) "pending_buf")
                  (.incDec .postInc (.arrow (.var sVar) "pending")))
                (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
                  (.paren (.paren (.cast (.typedef "uch" (.int .u8))
                    (.paren (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.paren (.arrow (.var sVar) "bi_buf")))
                      (.lit 8 .i32 .none .dec none))))))))]],
            .expr (.assign .eq (.arrow (.var sVar) "bi_buf")
              (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.var "val"))
                (.paren (.binary .sub (.lit 16 .i32 .none .dec none) (.arrow (.var sVar) "bi_valid"))))),
            .expr (.assign .addEq (.arrow (.var sVar) "bi_valid")
              (.binary .sub (.var "len") (.lit 16 .i32 .none .dec none)))])
          (some (.block [
            .expr (.assign .orEq (.arrow (.var sVar) "bi_buf")
              (.binary .shl (.cast (.typedef "ush" (.int .u16)) (.paren valExpr)) (.arrow (.var sVar) "bi_valid"))),
            .expr (.assign .addEq (.arrow (.var sVar) "bi_valid") (.var "len"))]))]) := by
  have hbv_le := sh.bvLe
  have hbv_i : (BitVec.ofInt IntKind.i32.bits (biValid : Int)).toInt = (biValid : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hlen_i : (BitVec.ofInt IntKind.i32.bits (lenVal : Int)).toInt = (lenVal : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  -- Block entry: `int len = lenExpr;`
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine vcExprR_mono ?_ hlen
  rintro rv _ s2 _ _ ⟨hs2, ik, bv, rfl, hlen_eq⟩
  rcases hs2.symm with rfl
  dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast,
    CTy.stripConst, valIntNum]
  rw [hlen_eq]
  refine ⟨by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits, ptrDiffLimit_val]; decide,
    by simp only [alignofTy_int, IntKind.align]; decide, hstk_len, ⟨_, rfl⟩, fun _ hr => ?_⟩
  subst hr
  let sL : SymState := { s with regs := ("len", .int .i32 (BitVec.ofInt IntKind.i32.bits (lenVal : Int)), .int .i32) :: s.regs }
  have hsVarL : sL.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) := by
    dsimp only [sL, RegEnv.lookup]; rw [beq_false_of_ne hsne_len.symm]; exact hsVar
  have hlenL : sL.regs.lookup "len" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (lenVal : Int)), .int .i32) := by
    simp [sL, RegEnv.lookup]
  -- Condition: `s->bi_valid > (int)16 - len`
  dsimp only [vcDeclList]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_var_structAt hsVarL (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_valid (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_lit_mk]
  dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast, valIntNum]
  unfold vcExprR; rw [hlenL]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
  dsimp only [valIntNum, Sem.ofIntExact, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
  simp only [IntKind.signed, ↓reduceIte]
  have h16_i : (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 16).toInt).toInt = 16 := by decide
  rw [h16_i, hlen_i]
  have h16_i2 : (BitVec.ofInt IntKind.i32.bits 16).toInt = 16 := by decide
  have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
  have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
  rw [h16_i2, hlen_i, hmin32, hmax32]
  have hsub_in : -2147483648 ≤ (16 : Int) - (lenVal : Int) ∧ (16 : Int) - (lenVal : Int) ≤ 2147483647 := by omega
  rw [decide_eq_true hsub_in.1, decide_eq_true hsub_in.2]
  refine ⟨fun _ => rfl, ?_⟩
  rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
  dsimp only [valIntNum]
  simp only [↓reduceIte]
  have hsub_bv : BitVec.ofInt IntKind.i32.bits 16 - BitVec.ofInt IntKind.i32.bits (lenVal : Int) =
      BitVec.ofInt IntKind.i32.bits (16 - (lenVal : Int)) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sub, h16_i2, hlen_i]
    simp only [IntKind.bits, BitVec.toInt_ofInt]
  have hsub_i : (BitVec.ofInt IntKind.i32.bits (16 - (lenVal : Int))).toInt = 16 - (lenVal : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨trivial, ?_⟩
  rw [hbv_i, hbv_i, hsub_bv, hsub_i, hsub_i]
  by_cases hgt : 16 - lenVal < biValid
  · have hcmp_t : Sem.cmpOrd .gt (biValid : Int) (16 - (lenVal : Int)) = true := by
      simp only [Sem.cmpOrd]; exact decide_eq_true (by omega)
    rw [hcmp_t]; simp only [vcBranch, vcTruthy, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    -- Then branch: `int val = (int)valExpr; ...`
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    rw [vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_cast_mk]
    refine vcExprR_mono ?_ hval
    rintro rv _ s2 mv2 mh2 ⟨hs2v, rfl, rfl, vik, vbv, rfl, hval15⟩
    rcases hs2v.symm with rfl
    dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast,
      CTy.stripConst, valIntNum]
    let valInt : Int := if vik.signed then vbv.toInt else (vbv.toNat : Int)
    let val32 : BV32 := BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits valInt).toInt
    have hval16_eq : BitVec.ofInt IntKind.u16.bits val32.toInt = BitVec.ofInt IntKind.u16.bits valInt := by
      dsimp only [val32]
      rw [BitVec.ofInt_toInt]
      apply BitVec.eq_of_toNat_eq
      simp only [IntKind.bits, BitVec.toNat_ofInt]
      have h32 : (BitVec.ofInt 32 valInt).toInt = Int.bmod valInt (2 ^ 32) := BitVec.toInt_ofInt ..
      rw [h32]
      have hdvd : ((2 ^ 16 : Nat) : Int) ∣ ((2 ^ 32 : Nat) : Int) := ⟨2 ^ 16, by decide⟩
      have hmod : (Int.bmod valInt (2 ^ 32)) % ((2 ^ 16 : Nat) : Int) = valInt % ((2 ^ 16 : Nat) : Int) := by
        have h1 : Int.bmod valInt (2 ^ 32) % ((2 ^ 32 : Nat) : Int) = valInt % ((2 ^ 32 : Nat) : Int) := Int.bmod_emod ..
        have h2 := congrArg (· % ((2 ^ 16 : Nat) : Int)) h1
        rwa [Int.emod_emod_of_dvd _ hdvd, Int.emod_emod_of_dvd _ hdvd] at h2
      rw [hmod]
    have hval16_lt : (BitVec.ofInt IntKind.u16.bits val32.toInt).toNat < 2 ^ 15 := by
      rw [hval16_eq]; exact hval15
    refine ⟨by simp only [sizeofTy_int, IntKind.bytes, IntKind.bits, ptrDiffLimit_val]; decide,
      by simp only [alignofTy_int, IntKind.align]; decide, hstk_val, ⟨val32, rfl⟩, fun _ hv => ?_⟩
    subst hv
    let sLV : SymState := { sL with regs := ("val", .int .i32 val32, .int .i32) :: sL.regs }
    have hsVarLV : sLV.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) := by
      dsimp only [sLV, RegEnv.lookup]; rw [beq_false_of_ne hsne_val.symm]; exact hsVarL
    have hvalLV : sLV.regs.lookup "val" = some (.int .i32 val32, .int .i32) := by simp [sLV, RegEnv.lookup]
    have hlenLV : sLV.regs.lookup "len" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (lenVal : Int)), .int .i32) := by
      simp [sLV, RegEnv.lookup, hlenL]
    -- 1. `s->bi_buf |= (ush)val << s->bi_valid;`
    dsimp only [vcDeclList]
    rw [vcStmtListGen_cons_mk]
    refine sh.vc_orEq_bi_buf (s := sLV) hsVarLV ?_ (fun m1 biBuf1 sh1 => ?_)
    · rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk, hvalLV, vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?,
        Sem.ofIntCast, valIntNum]
      simp only [IntKind.signed, ↓reduceIte]
      refine vcExprR_arrow_var_structAt hsVarLV (by decide) List.not_mem_nil rfl rfl sh.sAt
        fd_bi_valid (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
      rw [show IntKind.promote .u16 = .i32 from rfl]
      dsimp only [valIntNum, Sem.ofIntExact, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
      simp only [show IntKind.i32.signed = true from rfl, show IntKind.u16.signed = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [hbv_i, hmin32, hmax32]
      have hsh_lt : (BitVec.ofInt IntKind.u16.bits val32.toInt).toNat * 2 ^ biValid ≤ 2147483647 := by
        have hpow : 2 ^ biValid ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hbv_le
        have h1 : (BitVec.ofInt IntKind.u16.bits val32.toInt).toNat < 2 ^ 15 := hval16_lt
        have h2 : (2 ^ 15 - 1) * 2 ^ 16 ≤ 2147483647 := by decide
        have h3 := Nat.mul_le_mul (Nat.le_sub_one_of_lt h1) hpow
        omega
      have hcast : ((BitVec.ofInt IntKind.u16.bits val32.toInt).toNat : Int) * (2 ^ biValid : Int) =
          (((BitVec.ofInt IntKind.u16.bits val32.toInt).toNat * 2 ^ biValid : Nat) : Int) := by
        push_cast; rfl
      have hin : -2147483648 ≤ ((BitVec.ofInt IntKind.u16.bits val32.toInt).toNat : Int) * (2 ^ (biValid : Int).toNat : Int) ∧
          ((BitVec.ofInt IntKind.u16.bits val32.toInt).toNat : Int) * (2 ^ (biValid : Int).toNat : Int) ≤ 2147483647 := by
        rw [Int.toNat_natCast, hcast]; omega
      refine ⟨⟨by omega, by dsimp [IntKind.bits]; omega, by omega, ?_⟩, rfl, trivial, rfl, _, rfl⟩
      rw [decide_eq_true hin.1, decide_eq_true hin.2]; rfl
    -- 2. `put_short(s, s->bi_buf);`
    · dsimp only
      rw [vcStmtListGen_cons_mk]
      refine sh1.vc_put_short_bi_buf (s := { sLV with mem := m1 }) hsVarLV (hcap hgt) (fun m2 sh2 => ?_)
      -- 3. `s->bi_buf = (ush)val >> (16 - s->bi_valid);`
      dsimp only
      rw [vcStmtListGen_cons_mk]
      refine sh2.vc_write_bi_buf (s := { sLV with mem := m2 }) hsVarLV ?_ (fun m3 biBuf3 sh3 => ?_)
      · rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk, hvalLV, vcVarCont_some]
        refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
        dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?,
          Sem.ofIntCast, valIntNum]
        simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
        rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_lit_mk]
        refine vcExprR_arrow_var_structAt hsVarLV (by decide) List.not_mem_nil rfl rfl sh2.sAt
          fd_bi_valid (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
        rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
        dsimp only [valIntNum, Sem.ofIntExact, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
        simp only [IntKind.signed, ↓reduceIte]
        rw [h16_i2, hbv_i, h16_i2, hbv_i, hmin32, hmax32]
        have hs1 : -2147483648 ≤ (16 : Int) - (biValid : Int) ∧ (16 : Int) - (biValid : Int) ≤ 2147483647 := by omega
        rw [decide_eq_true hs1.1, decide_eq_true hs1.2]
        refine ⟨fun _ => rfl, ?_⟩
        rw [show IntKind.promote .u16 = .i32 from rfl]
        dsimp only [valIntNum]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hs1_bv : (BitVec.ofInt IntKind.i32.bits 16 - BitVec.ofInt IntKind.i32.bits (biValid : Int)).toInt =
            16 - (biValid : Int) := by
          rw [BitVec.toInt_sub, h16_i2, hbv_i]
          simp only [IntKind.bits]
          exact Int.bmod_eq_of_le (by omega) (by omega)
        rw [hs1_bv]
        exact ⟨⟨by omega, by dsimp [IntKind.bits]; omega⟩, trivial, trivial, .i32, _, rfl⟩
      -- 4. `s->bi_valid += len - 16;`
      · dsimp only
        rw [vcStmtListGen_singleton_mk]
        refine sh3.vc_addSubEq_bi_valid (s := { sLV with mem := m3 }) hsVarLV rfl
          (Or.inl ⟨rfl, by omega⟩) (biValid' := biValid + lenVal - 16) (by omega)
          (delta := (lenVal : Int) - 16) (by omega) ?_ (fun m4 sh4 => ?_)
        · rw [vcExprR_binary_mk, vcExprR_var_mk, hlenLV, vcVarCont_some]
          refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
          rw [vcExprR_lit_mk]
          dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
          rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
          dsimp only [valIntNum, Sem.ofIntExact, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
          simp only [IntKind.signed, ↓reduceIte]
          rw [hlen_i, h16_i2, hlen_i, h16_i2, hmin32, hmax32]
          have hs2 : -2147483648 ≤ (lenVal : Int) - 16 ∧ (lenVal : Int) - 16 ≤ 2147483647 := by omega
          rw [decide_eq_true hs2.1, decide_eq_true hs2.2]
          refine ⟨fun _ => rfl, trivial, trivial, trivial, ?_⟩
          congr 1
          apply BitVec.eq_of_toInt_eq
          rw [BitVec.toInt_sub, hlen_i, h16_i2]
          simp only [IntKind.bits, BitVec.toInt_ofInt]
        · dsimp only [SymState.exitBlock, sLV, sL]
          simp only [List.length_cons, Nat.add_sub_cancel_left, List.drop_succ_cons, List.drop_zero,
            Nat.sub_self, List.take_zero, List.map_nil, freeStack_nil]
          have sh4' := sh4.widen_written (w2 := "bi_valid" :: "bi_buf" :: "pending" :: writtenSt) (fun w hw => by
            simp only [List.mem_cons] at hw ⊢
            rcases hw with rfl | rfl | rfl | rfl | hw
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr hw)))
          exact hk m4 biBuf3 (by simpa only [hgt, ↓reduceIte] using sh4')
  · have hcmp_f : Sem.cmpOrd .gt (biValid : Int) (16 - (lenVal : Int)) = false := by
      simp only [Sem.cmpOrd]; exact decide_eq_false (by omega)
    rw [hcmp_f]; simp only [vcBranch, vcTruthy, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    -- Else branch: `s->bi_buf |= (ush)(valExpr) << s->bi_valid; s->bi_valid += len;`
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine sh.vc_orEq_bi_buf (s := sL) hsVarL ?_ (fun m1 biBuf1 sh1 => ?_)
    · rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk]
      refine vcExprR_mono ?_ hval
      rintro rv _ s2 mv2 mh2 ⟨hs2v, rfl, rfl, vik, vbv, rfl, hval15⟩
      rcases hs2v.symm with rfl
      dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?,
        Sem.ofIntCast, valIntNum]
      refine vcExprR_arrow_var_structAt hsVarL (by decide) List.not_mem_nil rfl rfl sh.sAt
        fd_bi_valid (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
      rw [show IntKind.promote .u16 = .i32 from rfl]
      dsimp only [valIntNum, Sem.ofIntExact, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
      simp only [show IntKind.i32.signed = true from rfl, show IntKind.u16.signed = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [hbv_i, hmin32, hmax32]
      let valInt : Int := if vik.signed then vbv.toInt else (vbv.toNat : Int)
      have hsh_lt : (BitVec.ofInt IntKind.u16.bits valInt).toNat * 2 ^ biValid ≤ 2147483647 := by
        have hpow : 2 ^ biValid ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hbv_le
        have h1 : (BitVec.ofInt IntKind.u16.bits valInt).toNat < 2 ^ 15 := hval15
        have h2 : (2 ^ 15 - 1) * 2 ^ 16 ≤ 2147483647 := by decide
        have h3 := Nat.mul_le_mul (Nat.le_sub_one_of_lt h1) hpow
        omega
      have hcast : ((BitVec.ofInt IntKind.u16.bits valInt).toNat : Int) * (2 ^ biValid : Int) =
          (((BitVec.ofInt IntKind.u16.bits valInt).toNat * 2 ^ biValid : Nat) : Int) := by
        push_cast; rfl
      have hin : -2147483648 ≤ ((BitVec.ofInt IntKind.u16.bits valInt).toNat : Int) * (2 ^ (biValid : Int).toNat : Int) ∧
          ((BitVec.ofInt IntKind.u16.bits valInt).toNat : Int) * (2 ^ (biValid : Int).toNat : Int) ≤ 2147483647 := by
        rw [Int.toNat_natCast, hcast]; omega
      refine ⟨⟨by omega, by dsimp [IntKind.bits]; omega, by omega, ?_⟩, rfl, trivial, rfl, _, rfl⟩
      rw [decide_eq_true hin.1, decide_eq_true hin.2]; rfl
    · dsimp only
      rw [vcStmtListGen_singleton_mk]
      refine sh1.vc_addSubEq_bi_valid (s := { sL with mem := m1 }) hsVarL rfl
        (Or.inl ⟨rfl, by omega⟩) (biValid' := biValid + lenVal) (by omega)
        (delta := (lenVal : Int)) (by omega) ?_ (fun m2 sh2 => ?_)
      · rw [vcExprR_var_mk, hlenL, vcVarCont_some]
        exact ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, rfl⟩
      · dsimp only [SymState.exitBlock, sL]
        simp only [List.length_cons, Nat.add_sub_cancel_left, List.drop_succ_cons, List.drop_zero,
          Nat.sub_self, List.take_zero, List.map_nil, freeStack_nil]
        have sh2' := sh2.widen_written (w2 := "bi_valid" :: "bi_buf" :: "pending" :: writtenSt) (fun w hw => by
          simp only [List.mem_cons] at hw ⊢
          rcases hw with rfl | rfl | hw
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr hw)))
        exact hk m2 biBuf1 (by simpa only [hgt, ↓reduceIte] using sh2')

private theorem not_mem_bs_of_bne {fld : String}
    (h : (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true) :
    fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl) <;> cases h

private theorem hrv_u16_loop {tags : TypeEnv} {mInit m : Mem} {b : BlockId}
    (hrv : ∀ off, 212 ≤ off → off + 2 ≤ 5900 →
      Sem.readVal tags m b (Int64.ofNat off) (.int .u16) = Sem.readVal tags mInit b (Int64.ofNat off) (.int .u16))
    {base n : Nat} (hlo : 212 ≤ base) (hhi : base + 4 * n + 2 ≤ 5900)
    (hold : ∀ i < n, ∃ fc dl : BitVec 16,
      Sem.readVal tags mInit b (Int64.ofNat (base + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal tags mInit b (Int64.ofNat (base + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) :
    ∀ i < n, ∃ fc dl : BitVec 16,
      Sem.readVal tags m b (Int64.ofNat (base + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal tags m b (Int64.ofNat (base + 4 * i + 2)) (.int .u16) = some (.int .u16 dl) := by
  intro i hi
  rcases hold i hi with ⟨fc, dl, h1, h2⟩
  exact ⟨fc, dl, (hrv (base + 4 * i) (by omega) (by omega)).trans h1,
    (hrv (base + 4 * i + 2) (by omega) (by omega)).trans h2⟩

private theorem deflateStateInvCore_bitStream_frame {tags : TypeEnv} {gEnv : Env}
    {mInit m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInvCore tags gEnv mInit (.ptr sb soff) dw)
    (hsb_eq : m.blocks sb = mInit.blocks sb)
    (hwin_eq : m.blocks dw.winBid = mInit.blocks dw.winBid)
    (hprev_eq : m.blocks dw.prevBid = mInit.blocks dw.prevBid)
    (hhead_eq : m.blocks dw.headBid = mInit.blocks dw.headBid)
    (hst_meta : ∀ s0, mInit.blocks dw.stBid = some s0 →
      ∃ s1, m.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind)
    (hrf_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags mInit (.ptr dw.stBid 0) "internal_state" fld)
    (hrv_ptr : ∀ off el, 212 ≤ off → off + 8 ≤ 5900 →
      Sem.readVal tags m dw.stBid (Int64.ofNat off) (.ptr el) =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) (.ptr el))
    (hrv_i32 : ∀ off, 212 ≤ off → off + 4 ≤ 5900 →
      Sem.readVal tags m dw.stBid (Int64.ofNat off) (.int .i32) =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) (.int .i32))
    (hrv_u16 : ∀ off, 212 ≤ off → off + 2 ≤ 5900 →
      Sem.readVal tags m dw.stBid (Int64.ofNat off) (.int .u16) =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) (.int .u16))
    (hrv_u8 : ∀ off, 212 ≤ off → off + 1 ≤ 5900 →
      Sem.readVal tags m dw.stBid (Int64.ofNat off) (.int .u8) =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) (.int .u8))
    (hpbuf_new : ∃ litBuf pbufSize pOutOff pending symNext symEnd optLen staticLen matches_ biBuf biValid biUsed pblk,
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbufSize ∧
      readField? tags m (.ptr dw.stBid 0) "internal_state" "pending_buf" = some (.ptr dw.pbufBid 0) ∧
      readField? tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pending ∧
      readField? tags m (.ptr dw.stBid 0) "internal_state" "sym_buf" = some (.ptr dw.pbufBid (Int64.ofNat litBuf)) ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some symEnd ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "opt_len" = some optLen ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "static_len" = some staticLen ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "bi_buf" = some biBuf ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some biValid ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_used" = some biUsed ∧
      128 ≤ litBuf ∧ litBuf ≤ 32768 ∧
      pbufSize = 4 * litBuf ∧ symEnd = (litBuf - 1) * 3 ∧ symNext ≤ symEnd ∧
      pOutOff + pending ≤ pbufSize ∧ 0 ≤ biValid ∧ biValid ≤ 16 ∧
      (pending = 0 → pOutOff = 0) ∧ (8 ≤ biValid → pOutOff = 0) ∧
      (16 ≤ biValid → pending + 2 ≤ pbufSize) ∧ (8 ≤ biValid → pending + 1 ≤ pbufSize) ∧
      m.blocks dw.pbufBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
      pbufSize ≤ pblk.size ∧ 1 ≤ pblk.align ∧
      (∀ j < pending, ∃ u : UInt8, pblk.bytes (pOutOff + j) = .byte u) ∧
      (∀ j < symNext, ∃ u : UInt8, pblk.bytes (litBuf + j) = .byte u))
    (hsymt_new : DeflateSymTreeInv tags m dw) :
    DeflateStateInvCore tags gEnv m (.ptr sb soff) dw := by
  have hrn_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readNatField?; rw [hrf_un fld hnf]
  have hri_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readIntField?; rw [hrf_un fld hnf]
  refine ⟨hinv.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpbuf_new, ?_, ?_,
    hrv_u16_loop hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrv_u16_loop hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrv_u16_loop hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, ?_, ?_, hsymt_new⟩
  · rcases hinv.2.1 with ⟨sb0, hsb0, hk0, hp0, hsz0, hal0⟩
    obtain ⟨sb1, hsb1, hsz1, hal1, hp1, hk1⟩ := hst_meta sb0 hsb0
    exact ⟨sb1, hsb1, hk1.trans hk0, hp1.trans hp0, hsz1 ▸ hsz0, hal1 ▸ hal0⟩
  · exact (readField?_congr_block tags hsb_eq).trans hinv.2.2.1
  · exact (readField?_congr_block tags hsb_eq).trans hinv.2.2.2.1
  · exact (readField?_congr_block tags hsb_eq).trans hinv.2.2.2.2.1
  · rcases hinv.2.2.2.2.2.1 with ⟨op, hop, h⟩; exact ⟨op, (readField?_congr_block tags hsb_eq).trans hop, h⟩
  · rcases hinv.2.2.2.2.2.2.1 with ⟨ad, had⟩; exact ⟨ad, (readNatField?_congr_block tags hsb_eq).trans had⟩
  · exact (hrf_un "strm" rfl).trans hinv.2.2.2.2.2.2.2.1
  · rcases hinv.2.2.2.2.2.2.2.2.1 with ⟨st, hst, hm⟩; exact ⟨st, (hri_un "status" rfl).trans hst, hm⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.1 with ⟨w, hw1, hlo, hhi, hng⟩
    exact ⟨w, (hri_un "wrap" rfl).trans hw1, hlo, hhi, fun h => (hri_un "status" rfl).trans (hng h)⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.1 with ⟨g, hg, h⟩; exact ⟨g, (hrf_un "gzhead" rfl).trans hg, h⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨gi, me, lf, lv, st, h1, h2, h2e, h3, h4, h4l, h4h, h5, h5l, h5h⟩
    exact ⟨gi, me, lf, lv, st, (hrn_un "gzindex" rfl).trans h1, (hrn_un "method" rfl).trans h2, h2e,
      (hri_un "last_flush" rfl).trans h3, (hri_un "level" rfl).trans h4, h4l, h4h,
      (hri_un "strategy" rfl).trans h5, h5l, h5h⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wb, ws, wm, wins, hw1, hw2, hw3, hw4, hwb1, hwb2, hws, hwm, hwins, hwinp, hwinH, hprevp, hprevH, hprevBA, hprevNP, hhash, hmatch⟩
    refine ⟨wb, ws, wm, wins,
      (hrn_un "w_bits" rfl).trans hw1, (hrn_un "w_size" rfl).trans hw2,
      (hrn_un "w_mask" rfl).trans hw3, (hrn_un "window_size" rfl).trans hw4,
      hwb1, hwb2, hws, hwm, hwins,
      (hrf_un "window" rfl).trans hwinp, hwinH.congr_blocks hwin_eq,
      (hrf_un "prev" rfl).trans hprevp, hprevH.congr_blocks hprev_eq,
      fun blk hb => hprevBA blk (hprev_eq ▸ hb), hprevNP.congr_block hprev_eq, ?_, ?_⟩
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, hi1, hi2, hi3, hi4, hi5, hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih, hhp, hhb, hhk, hhpr, hhsz, hhal, hhba, hhrd⟩
      refine ⟨ih, hb, hs, hm, hsh, hblk,
        (hrn_un "ins_h" rfl).trans hi1, (hrn_un "hash_bits" rfl).trans hi2,
        (hrn_un "hash_size" rfl).trans hi3, (hrn_un "hash_mask" rfl).trans hi4,
        (hrn_un "hash_shift" rfl).trans hi5,
        hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih,
        (hrf_un "head" rfl).trans hhp, hhead_eq.trans hhb, hhk, hhpr, hhsz, hhal, hhba, ?_⟩
      intro i hi; rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hhrd i hi
    · rcases hmatch with ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
        f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwb_eq, hwcon⟩
      exact ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
        (hri_un "block_start" rfl).trans f1, (hrn_un "match_length" rfl).trans f2,
        (hrn_un "prev_match" rfl).trans f3, (hri_un "match_available" rfl).trans f4,
        (hrn_un "strstart" rfl).trans f5, (hrn_un "match_start" rfl).trans f6,
        (hrn_un "lookahead" rfl).trans f7, (hrn_un "prev_length" rfl).trans f8,
        (hrn_un "max_chain_length" rfl).trans f9, (hrn_un "max_lazy_match" rfl).trans f10,
        (hrn_un "good_match" rfl).trans f11, (hri_un "nice_match" rfl).trans f12,
        (hrn_un "insert" rfl).trans f13, (hri_un "slid" rfl).trans f14,
        (hrn_un "high_water" rfl).trans f15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwin_eq.trans hwb_eq, hwcon⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨b1, b2, b3, g1, g2, g3, r1, r2, r3, r4, r5, r6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hrv_ptr 2904 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r1,
      (hrv_ptr 2920 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r2,
      (hrv_ptr 2928 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r3,
      (hrv_ptr 2944 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r4,
      (hrv_ptr 2952 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r5,
      (hrv_ptr 2968 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r6⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lm, dm, bm, hl, hm, r1, r2, r3, r4, r5, c1, c2, c3, c4⟩
    exact ⟨lm, dm, bm, hl, hm,
      (hrv_i32 2912 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r1,
      (hrv_i32 2936 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r2,
      (hrv_i32 2960 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r3,
      (hri_un "heap_len" rfl).trans r4,
      (hri_un "heap_max" rfl).trans r5, c1, c2, c3, c4⟩
  · intro i hi; rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨bv, hb⟩
    exact ⟨bv, (hrv_u16 (2976 + 2 * i) (by omega) (by omega)).trans hb⟩
  · intro i hi; rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨bv, hb⟩
    exact ⟨bv, (hrv_u8 (5308 + i) (by omega) (by omega)).trans hb⟩
  · intro level matches_ wsize hsize strstart insert hl hm hws hhs hss hins
    rw [hri_un "level" rfl] at hl; rw [hrn_un "matches" rfl] at hm
    rw [hrn_un "w_size" rfl] at hws; rw [hrn_un "insert" rfl] at hins
    rw [hrn_un "hash_size" rfl] at hhs; rw [hrn_un "strstart" rfl] at hss
    rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 level matches_ wsize hsize strstart insert
      hl hm hws hhs hss hins with ⟨c2, c3⟩
    exact ⟨fun h => ValidPrevChain.congr_blocks hhead_eq hprev_eq (c2 h),
      fun h => SlidOnceValid.congr_blocks hhead_eq hprev_eq (c3 h)⟩

private theorem symFreq_congr_bytes {pblk0 pblk1 : Block} {litBuf : Nat} :
    ∀ n, (∀ j < 3 * n, pblk1.bytes (litBuf + j) = pblk0.bytes (litBuf + j)) →
      (∀ k < n, symDistAt pblk1 litBuf k = symDistAt pblk0 litBuf k) ∧
      (∀ i, symLtreeFreq pblk1 litBuf n i = symLtreeFreq pblk0 litBuf n i) ∧
      (∀ i, symDtreeFreq pblk1 litBuf n i = symDtreeFreq pblk0 litBuf n i)
  | 0, _ => ⟨fun _ hk => False.elim (Nat.not_lt_zero _ hk), fun _ => rfl, fun _ => rfl⟩
  | n + 1, hby => by
    obtain ⟨ihd, ihl, ihdt⟩ := symFreq_congr_bytes n (fun j hj => hby j (by omega))
    have hd_n : symDistAt pblk1 litBuf n = symDistAt pblk0 litBuf n := by
      unfold symDistAt
      rw [show litBuf + 3 * n + 1 = litBuf + (3 * n + 1) by omega,
        hby (3 * n) (by omega), hby (3 * n + 1) (by omega)]
    have hlc_n : symLcAt pblk1 litBuf n = symLcAt pblk0 litBuf n := by
      unfold symLcAt
      rw [show litBuf + 3 * n + 2 = litBuf + (3 * n + 2) by omega, hby (3 * n + 2) (by omega)]
    refine ⟨fun k hk => ?_, fun i => ?_, fun i => ?_⟩
    · by_cases heq : k = n
      · subst heq; exact hd_n
      · exact ihd k (by omega)
    · simp only [symLtreeFreq, hd_n, hlc_n, ihl i]
    · simp only [symDtreeFreq, hd_n, ihdt i]

/-- Lift a `BitStreamHeap` back into full `DeflateStateInv` when only bit-stream fields
(`bi_buf`, `bi_valid`, `bi_used`, `pending`) and `pending_buf[pend0..pend)` were modified. -/
theorem BitStreamHeap.to_deflateStateInv {prog : Prog} {gEnv : Env} {m0 mInit m : Mem} {os0 osInit os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat} {writtenSt : List String}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCore prog.tags gEnv mInit (.ptr sb soff) dw)
    (hrest : DeflateStateRestTail prog.tags mInit dw)
    (hsb : sb ∉ dw.ownedList)
    (sh : BitStreamHeap prog.tags mInit osInit m os dw.stBid dw.pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hw : ∀ w ∈ writtenSt, w ∈ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String))
    (hpbsz : readNatField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz)
    (hpend0 : readNatField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" "pending" = some pend0)
    (hpo_write : pend0 < pend → readField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hsym_safe : pend0 < pend →
      readNatField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∨
      ∃ litBuf, readNatField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧ pend ≤ litBuf)
    (hbv8 : biValid < 8)
    (hbiUsed : "bi_used" ∈ writtenSt → ∃ bu, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_used" = some bu) :
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw := by
  have hcomp := internalStateSchemaComplete_of_init h
  have hsb_some := DeflateStateInvCore.strm_blk_some h hinv
  have hwin_some : (mInit.blocks dw.winBid).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨_, (hinv.owned_heap dw.winBid (by simp [DeflateWitness.ownedList])).choose_spec.1⟩
  have hprev_some : (mInit.blocks dw.prevBid).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨_, (hinv.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])).choose_spec.1⟩
  have hhead_some : (mInit.blocks dw.headBid).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨_, (hinv.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])).choose_spec.1⟩
  have hsblk0 : mInit.blocks dw.stBid = some hinv.2.1.choose := hinv.2.1.choose_spec.1
  have hnd' := hinv.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hnd'
  have hsb_ne : sb ≠ dw.stBid ∧ sb ≠ dw.pbufBid := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb
    exact ⟨hsb.1, hsb.2.2.2.2⟩
  have heff := sh.eff_blocks_both
  have hsb_eq : m.blocks sb = mInit.blocks sb :=
    heff.2.2.1 sb hsb_some (fun ht => touchesBlock_nil _ ht)
      (fun h => by rcases h with h1 | h2; exact hsb_ne.1 h1; exact hsb_ne.2 h2) id
  have hwin_eq : m.blocks dw.winBid = mInit.blocks dw.winBid :=
    heff.2.2.1 dw.winBid hwin_some (fun ht => touchesBlock_nil _ ht)
      (fun h => by rcases h with h1 | h2; exact hnd'.1.1 h1.symm; exact hnd'.2.1.2.2 h2) id
  have hprev_eq : m.blocks dw.prevBid = mInit.blocks dw.prevBid :=
    heff.2.2.1 dw.prevBid hprev_some (fun ht => touchesBlock_nil _ ht)
      (fun h => by rcases h with h1 | h2; exact hnd'.1.2.1 h1.symm; exact hnd'.2.2.1.2 h2) id
  have hhead_eq : m.blocks dw.headBid = mInit.blocks dw.headBid :=
    heff.2.2.1 dw.headBid hhead_some (fun ht => touchesBlock_nil _ ht)
      (fun h => by rcases h with h1 | h2; exact hnd'.1.2.2.1 h1.symm; exact hnd'.2.2.2.1 h2) id
  have hrf_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => sh.readField?_unchanged hcomp hsblk0 (fun hfw => not_mem_bs_of_bne hnf (hw fld hfw))
  have hrn_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => by unfold readNatField?; rw [hrf_un fld hnf]
  have hrv_mid : ∀ off ty, 212 ≤ off → off + sizeofTy prog.tags ty ≤ 5900 →
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags mInit dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlo hhi
    refine sh.readVal_st_unchanged_range hsblk0 (fun i hi => ?_)
    have hoff : (Int64.ofNat off).toInt = (off : Int) := by
      have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      change (BitVec.ofNat 64 off).toInt = (off : Int)
      rw [BitVec.toInt_eq_toNat_cond, h1, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rw [hoff, Int.toNat_natCast]
    exact outsideStFields_of_bitStream hw (by omega) (by omega)
  have hrv_ptr : ∀ off el, 212 ≤ off → off + 8 ≤ 5900 →
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.ptr el) =
        Sem.readVal prog.tags mInit dw.stBid (Int64.ofNat off) (.ptr el) :=
    fun off el h1 h2 => hrv_mid off (.ptr el) h1 (by rw [sizeofTy_ptr]; exact h2)
  have hrv_i32 : ∀ off, 212 ≤ off → off + 4 ≤ 5900 →
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.int .i32) =
        Sem.readVal prog.tags mInit dw.stBid (Int64.ofNat off) (.int .i32) :=
    fun off h1 h2 => hrv_mid off (.int .i32) h1 (by rw [sizeofTy_int]; exact h2)
  have hrv_u16 : ∀ off, 212 ≤ off → off + 2 ≤ 5900 →
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.int .u16) =
        Sem.readVal prog.tags mInit dw.stBid (Int64.ofNat off) (.int .u16) :=
    fun off h1 h2 => hrv_mid off (.int .u16) h1 (by rw [sizeofTy_int]; exact h2)
  have hrv_u8 : ∀ off, 212 ≤ off → off + 1 ≤ 5900 →
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.int .u8) =
        Sem.readVal prog.tags mInit dw.stBid (Int64.ofNat off) (.int .u8) :=
    fun off h1 h2 => hrv_mid off (.int .u8) h1 (by rw [sizeofTy_int]; exact h2)
  have hpend_lt64 : pend < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
  have hpend_read : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend := by
    unfold readNatField?
    rw [sh.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt hpend_lt64]
  have hbb_read : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf" = some biBuf.toNat :=
    TreesCore.StructAt.readNatField?_u16 sh.sAt rfl fd_bi_buf (by vc_field_vals_tac) rfl
  have hbv_i : (BitVec.ofInt IntKind.i32.bits (biValid : Int)).toInt = (biValid : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbv_read : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some (biValid : Int) := by
    unfold readIntField?
    rw [sh.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)]
    simp only [bind, Option.bind, hbv_i]
  refine ⟨deflateStateInvCore_bitStream_frame hinv hsb_eq hwin_eq hprev_eq hhead_eq
    (fun s0 hs0 => by obtain ⟨s1, hs1, h1, h2, h3, h4, _⟩ := sh.stBlk_meta hs0; exact ⟨s1, hs1, h1, h2, h3, h4⟩)
    hrf_un hrv_ptr hrv_i32 hrv_u16 hrv_u8 ?_ ?_, ?_⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, pOutOff, pending0, symNext, symEnd, optLen, staticLen, matches_,
      biBuf0, biValid0, biUsed0, pblk0,
      hlb, hpbs0, hpbufp, hpout, hp0, hsbuf, hsnext, hsend, hopt, hstat, hmat, _, _, hbiu0,
      hl128, hl32k, hpbs_eq, hse_eq, hsn_le, hpo_le, _, _, hp0_po, _, _, _,
      hpblk0, hpk0, hprw0, hpsz0, hpal0, hpc0, hsc0⟩
    have hpbs_eq' : pbufSize = pbsz := Option.some.inj (hpbs0.symm.trans hpbsz)
    rcases hpbs_eq'.symm with rfl
    have hpend0_eq : pending0 = pend0 := Option.some.inj (hp0.symm.trans hpend0)
    rcases hpend0_eq.symm with rfl
    have hbiu' : ∃ bu, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_used" = some bu := by
      by_cases hmem : "bi_used" ∈ writtenSt
      · exact hbiUsed hmem
      · exact ⟨biUsed0, by unfold readIntField?; rw [sh.readField?_unchanged hcomp hsblk0 hmem]; exact hbiu0⟩
    rcases hbiu' with ⟨biUsed', hbiUsed'⟩
    have hpo_zero_of_write : pend0 < pend → pOutOff = 0 := by
      intro hlt
      have heq := hpout.symm.trans (hpo_write hlt)
      injection heq with hptr; injection hptr with _ hoff
      have h1 : (Int64.ofNat pOutOff).toInt = (0 : Int64).toInt := congrArg Int64.toInt hoff
      have h2 : (Int64.ofNat pOutOff).toInt = (pOutOff : Int) := by
        have hnat : (BitVec.ofNat 64 pOutOff).toNat = pOutOff := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := sh.pbszLt; omega)
        change (BitVec.ofNat 64 pOutOff).toInt = (pOutOff : Int)
        rw [BitVec.toInt_eq_toNat_cond, hnat, ite_eq_left_of_eq_true _ _ (eq_true (by have := sh.pbszLt; omega))]
      rw [h2, show (0 : Int64).toInt = 0 from rfl] at h1; omega
    have hpo_pend : pOutOff + pend ≤ pbsz := by
      by_cases hlt : pend0 < pend
      · rw [hpo_zero_of_write hlt, Nat.zero_add]; exact sh.pendLe
      · have heq : pend = pend0 := by have := sh.pendMono; omega
        rw [heq]; exact hpo_le
    rcases sh.pbufBlk with ⟨pblk1, hpblk1, hprw1, hpsz1, hpcon1⟩
    obtain ⟨pblk1', hpblk1', hmeta_p, _⟩ := heff.2.2.2.1 dw.pbufBid pblk0 hpblk0 (Or.inr (Or.inr rfl)) id
    rw [hpblk1, Option.some.injEq] at hpblk1'; subst pblk1'
    have hbv_ge0 : (0 : Int) ≤ (biValid : Int) := Int.natCast_nonneg biValid
    have hbv_le16 : (biValid : Int) ≤ 16 := Int.ofNat_le.mpr (Nat.le_of_lt (Nat.lt_trans hbv8 (by decide)))
    have hp0_imp : pend = 0 → pOutOff = 0 := fun h0 => hp0_po (Nat.eq_zero_of_le_zero (h0 ▸ sh.pendMono))
    have h8_false : ¬ (8 : Int) ≤ (biValid : Int) := by omega
    have h16_false : ¬ (16 : Int) ≤ (biValid : Int) := by omega
    refine ⟨litBuf, pbsz, pOutOff, pend, symNext, symEnd, optLen, staticLen, matches_,
      biBuf.toNat, (biValid : Int), biUsed', pblk1,
      (hrn_un "lit_bufsize" rfl).trans hlb, (hrn_un "pending_buf_size" rfl).trans hpbs0,
      (hrf_un "pending_buf" rfl).trans hpbufp, (hrf_un "pending_out" rfl).trans hpout,
      hpend_read, (hrf_un "sym_buf" rfl).trans hsbuf,
      (hrn_un "sym_next" rfl).trans hsnext, (hrn_un "sym_end" rfl).trans hsend,
      (hrn_un "opt_len" rfl).trans hopt, (hrn_un "static_len" rfl).trans hstat,
      (hrn_un "matches" rfl).trans hmat, hbb_read, hbv_read, hbiUsed',
      hl128, hl32k, hpbs_eq, hse_eq, hsn_le, hpo_pend, hbv_ge0, hbv_le16, hp0_imp,
      fun h8 => False.elim (h8_false h8), fun h16 => False.elim (h16_false h16), fun h8 => False.elim (h8_false h8),
      hpblk1, hmeta_p.2.2.2.1.trans hpk0, hprw1, hpsz1, hmeta_p.2.1 ▸ hpal0, ?_, ?_⟩
    · intro j hj
      by_cases hlt : pend0 < pend
      · have hpo0 := hpo_zero_of_write hlt; rw [hpo0, Nat.zero_add]
        by_cases hj0 : j < pend0
        · have he := sh.eff; simp only [show pend0 ≠ pend from by omega, ↓reduceIte] at he
          obtain ⟨pb', hpb', _, hout⟩ := he.2.2.2.1 dw.pbufBid pblk0 hpblk0 (Or.inl ⟨(dw.pbufBid, pend0, pend), .tail _ (.head _), rfl⟩) id
          rw [hpblk1, Option.some.injEq] at hpb'; subst pb'
          have hnot : ¬ InMutRanges [(dw.stBid, 0, 5968), (dw.pbufBid, pend0, pend)] dw.pbufBid j := by
            rintro ⟨r, hr, hrb, h1, h2⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact sh.hne hrb
            · dsimp only at h1; omega
          rw [hout id j hnot]; simpa [hpo0] using hpc0 j hj0
        · exact hpcon1 j (by omega) hj
      · have heq : pend0 = pend := by have := sh.pendMono; omega
        have he := sh.eff; simp only [heq, ↓reduceIte] at he
        have hpeq : m.blocks dw.pbufBid = mInit.blocks dw.pbufBid :=
          he.2.2.1 dw.pbufBid (by simp [hpblk0])
            (fun ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact sh.hne hrb) id id
        rw [hpblk1, hpblk0, Option.some.injEq] at hpeq; subst hpeq
        exact hpc0 j (by omega)
    · intro j hj
      by_cases hlt : pend0 < pend
      · by_cases hin : pend0 ≤ litBuf + j ∧ litBuf + j < pend
        · exact hpcon1 (litBuf + j) hin.1 hin.2
        · have he := sh.eff; simp only [show pend0 ≠ pend from by omega, ↓reduceIte] at he
          obtain ⟨pb', hpb', _, hout⟩ := he.2.2.2.1 dw.pbufBid pblk0 hpblk0 (Or.inl ⟨(dw.pbufBid, pend0, pend), .tail _ (.head _), rfl⟩) id
          rw [hpblk1, Option.some.injEq] at hpb'; subst pb'
          have hnot : ¬ InMutRanges [(dw.stBid, 0, 5968), (dw.pbufBid, pend0, pend)] dw.pbufBid (litBuf + j) := by
            rintro ⟨r, hr, hrb, h1, h2⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact sh.hne hrb
            · dsimp only at h1 h2; omega
          rw [hout id (litBuf + j) hnot]; exact hsc0 j hj
      · have heq : pend0 = pend := by have := sh.pendMono; omega
        have he := sh.eff; simp only [heq, ↓reduceIte] at he
        have hpeq : m.blocks dw.pbufBid = mInit.blocks dw.pbufBid :=
          he.2.2.1 dw.pbufBid (by simp [hpblk0])
            (fun ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact sh.hne hrb) id id
        rw [hpblk1, hpblk0, Option.some.injEq] at hpeq; subst hpeq
        exact hsc0 j hj
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with
      ⟨litBuf, symNext, optLen, staticLen, pblk0, f1, f2, f3, f4, hp0, ho, hs, hmod, hd, hlt1, hdt1, hbl1⟩
    rcases sh.pbufBlk with ⟨pblk1, hpblk1, _⟩
    have hby_sym : ∀ j < 3 * (symNext / 3), pblk1.bytes (litBuf + j) = pblk0.bytes (litBuf + j) := by
      intro j hj
      by_cases hlt : pend0 < pend
      · rcases hsym_safe hlt with hsn0 | ⟨lb', hlb', hple_lb⟩
        · have : symNext = 0 := Option.some.inj (f2.symm.trans hsn0)
          omega
        · have hlb_eq : lb' = litBuf := Option.some.inj (hlb'.symm.trans f1)
          rcases hlb_eq.symm with rfl
          have he := sh.eff; simp only [show pend0 ≠ pend from by omega, ↓reduceIte] at he
          obtain ⟨pb', hpb', _, hout⟩ := he.2.2.2.1 dw.pbufBid pblk0 hp0
            (Or.inl ⟨(dw.pbufBid, pend0, pend), .tail _ (.head _), rfl⟩) id
          rw [hpblk1, Option.some.injEq] at hpb'; subst pb'
          have hnot : ¬ InMutRanges [(dw.stBid, 0, 5968), (dw.pbufBid, pend0, pend)] dw.pbufBid (litBuf + j) := by
            rintro ⟨r, hr, hrb, _, h2⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact sh.hne hrb
            · dsimp only at h2; omega
          exact hout id (litBuf + j) hnot
      · have heq : pend0 = pend := by have := sh.pendMono; omega
        have he := sh.eff; simp only [heq, ↓reduceIte] at he
        have hpeq : m.blocks dw.pbufBid = mInit.blocks dw.pbufBid :=
          he.2.2.1 dw.pbufBid (by simp [hp0])
            (fun ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact sh.hne hrb) id id
        rw [hpblk1, hp0, Option.some.injEq] at hpeq; subst hpeq; rfl
    obtain ⟨hd_eq, hlt_eq, hdt_eq⟩ := symFreq_congr_bytes (symNext / 3) hby_sym
    refine ⟨litBuf, symNext, optLen, staticLen, pblk1,
      (hrn_un "lit_bufsize" rfl).trans f1, (hrn_un "sym_next" rfl).trans f2,
      (hrn_un "opt_len" rfl).trans f3, (hrn_un "static_len" rfl).trans f4,
      hpblk1, ho, hs, hmod, fun k hk => hd_eq k hk ▸ hd k hk, ?_, ?_, ?_⟩
    · intro i hi; rw [hlt_eq i]; exact (hrv_u16 _ (by omega) (by omega)).trans (hlt1 i hi)
    · intro i hi; rw [hdt_eq i]; exact (hrv_u16 _ (by omega) (by omega)).trans (hdt1 i hi)
    · intro i hi; exact (hrv_u16 _ (by omega) (by omega)).trans (hbl1 i hi)
  · have hri_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
          readIntField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" fld :=
      fun fld hnf => by unfold readIntField?; rw [hrf_un fld hnf]
    rcases hrest with ⟨⟨hgz, hmatch⟩, hhash, hidle⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro _ bv' _ hbv' _
      have heq := Option.some.inj (hbv_read.symm.trans hbv')
      omega
    · intro hnull st hst_f
      rw [hrf_un "gzhead" rfl] at hnull; rw [hri_un "status" rfl] at hst_f
      exact hgz hnull st hst_f
    · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
      rw [hrn_un "match_length" rfl] at f1; rw [hri_un "match_available" rfl] at f2
      rw [hrn_un "lookahead" rfl] at f3; rw [hri_un "level" rfl] at f4
      rw [hri_un "strategy" rfl] at f5; rw [hri_un "last_flush" rfl] at f6
      rw [hri_un "block_start" rfl] at f7; rw [hrn_un "strstart" rfl] at f8
      rw [hrn_un "insert" rfl] at f9
      exact hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    · refine ⟨?_, DeflateHeadHorizon.of_reads (hri_un "level" rfl) (hrn_un "matches" rfl) (hrn_un "hash_size" rfl) (hrn_un "w_size" rfl) (hrn_un "strstart" rfl) (hrn_un "lookahead" rfl) hhead_eq hhash.2⟩
      intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
      rw [hri_un "level" rfl] at f1; rw [hrn_un "matches" rfl] at f2
      rw [hrn_un "hash_size" rfl] at f3; rw [hrn_un "w_size" rfl] at f4
      rw [hrn_un "strstart" rfl] at f5; rw [hrn_un "insert" rfl] at f6
      obtain ⟨hh1, hh2⟩ := hhash.1 lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
      refine ⟨fun ho i hi => ?_, fun ha => (hh2 ha).congr_blocks hhead_eq hprev_eq⟩
      obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq prog.tags hhead_eq]; exact hrv, hlt⟩
    · intro lk lv lf bs ss f1 f2 f3 f4 f5
      rw [hrn_un "lookahead" rfl] at f1; rw [hri_un "level" rfl] at f2
      rw [hri_un "last_flush" rfl] at f3; rw [hri_un "block_start" rfl] at f4
      rw [hrn_un "strstart" rfl] at f5
      exact hidle lk lv lf bs ss f1 f2 f3 f4 f5

/-! ## 3. Leaf & Bit-Output Functions (1–6) -/

/-! ### 3.1 `bi_reverse` -/

def BiReversePre (_ : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ (code : BVU32) (len : BV32),
    args = [.int .u32 code, .int .i32 len] ∧
    1 ≤ len.toInt ∧ len.toInt ≤ 31

def BiReverseRet (args : List Val) (rv : Val) : Prop :=
  ∃ (code : BVU32) (len : BV32),
    args = [.int .u32 code, .int .i32 len] ∧
    rv = .int .u32 (BitVec.ofNat 32 (revBits code.toNat len.toInt.toNat))

private def biReverseInv (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (code0 code res : BVU32) (len0 len : BV32) (j : Nat),
    s0.regs.lookup "code" = some (.int .u32 code0, .int .u32) ∧
    s0.regs.lookup "len" = some (.int .i32 len0, .int .i32) ∧
    s.regs.lookup "code" = some (.int .u32 code, .int .u32) ∧
    s.regs.lookup "len" = some (.int .i32 len, .int .i32) ∧
    s.regs.lookup "res" = some (.int .u32 res, .int .u32) ∧
    s.stack = s0.stack ∧ s.mem = s0.mem ∧ s.os = s0.os ∧
    1 ≤ len0.toInt ∧ len0.toInt ≤ 31 ∧
    1 ≤ len.toInt ∧ len.toInt ≤ len0.toInt ∧
    j + len.toInt.toNat = len0.toInt.toNat ∧
    code.toNat = code0.toNat / 2 ^ j ∧
    res.toNat = 2 * revBits code0.toNat j ∧
    n = len.toInt.toNat

private def biReverseMeas (s : SymState) : Nat :=
  match s.regs.lookup "len" with
  | some (.int .i32 len, _) => len.toInt.toNat
  | _ => 0

private def biReverseAnn : AnnStmt :=
  annotateCStmt { loops := fun i => if i = 0 then some ⟨biReverseInv, biReverseMeas⟩ else none }
    treesTU_fn_bi_reverse.body

private theorem biReverseAnn_erase :
    biReverseAnn.erase = treesTU_fn_bi_reverse.body :=
  erase_annotateCStmt _ treesTU_fn_bi_reverse.body

private theorem biReverse_step_arith {l0 len len2 : Int} {j : Nat}
    (_hlen_1 : 1 ≤ len) (hlen_le : len ≤ l0)
    (hj_sum : j + len.toNat = l0.toNat) (hlen2 : len2 = len - 1) (hpos : 0 < len2) :
    len2.toNat < len.toNat ∧ 1 ≤ len2 ∧ len2 ≤ l0 ∧ j + 1 + len2.toNat = l0.toNat := by omega

private theorem biReverse_exit_arith {l0 len len2 : Int} {j : Nat}
    (_hlen_1 : 1 ≤ len) (hj_sum : j + len.toNat = l0.toNat)
    (hlen2 : len2 = len - 1) (hnp : ¬ 0 < len2) :
    j + 1 = l0.toNat := by omega

theorem biReverse_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_bi_reverse biReverseAnn BiReversePre
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ BiReverseRet args rv) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨code0, len0, rfl, hlen1, hlen31⟩
  dsimp only [treesTU_fn_bi_reverse, biReverseAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?,
    Sem.ofIntCast, CTy.stripConst, valIntNum]
  simp only [IntKind.signed, ↓reduceIte]
  refine ⟨by simp only [sizeofTy_int, IntKind.bytes, ptrDiffLimit_val]; decide,
    by simp only [alignofTy_int, IntKind.align]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩
  subst hr
  dsimp only [vcDeclList]
  rw [vcStmtListGen_cons_mk]
  refine vcStmtGen_doWhileLoop_intro ?hinit ?hstep
  case hinit =>
    refine ⟨code0, code0, 0, len0, len0, 0,
      rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, hlen1, hlen31, hlen1, Int.le_refl _, by omega,
      by simp, by simp [revBits], ?_⟩
    simp [biReverseMeas, RegEnv.lookup]
  case hstep =>
    rintro n ⟨r1, stk1, m1, os1⟩ ⟨c0, code, res, l0, len, j,
      hc0, hl0, hrc, hrl, hrr, hstk, hmem, hos, hl0_1, hl0_31, hlen_1, hlen_le, hj_sum, hcode_eq, hres_eq, hn_eq⟩
    dsimp only at hc0 hl0 hrc hrl hrr hstk hmem hos
    subst stk1 m1 os1
    have hc0_eq : c0 = code0 := by simp [RegEnv.lookup] at hc0; exact hc0.symm
    have hl0_eq : l0 = len0 := by simp [RegEnv.lookup] at hl0; exact hl0.symm
    subst hc0_eq hl0_eq
    have hreg_len : ∀ (r : RegEnv) (k : String) (v : Val) (ty : CTy),
        (r.set k v ty).length = r.length := by
      intro r k v ty; induction r with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨y, ov, oty⟩; simp only [RegEnv.set]; split <;> simp [ih]
    -- 1. `res |= code & 1;`
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    rw [vcExprDiscard_assign_var_mk, hrr, vcDiscardAssignVarCont_some]
    rw [vcExprR_binary_mk, vcExprR_var_mk, hrc, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.usualArith .u32 .i32 = .u32 from rfl]
    dsimp only [valIntNum]
    simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, List.not_mem_nil, rfl, ?_⟩
    rw [hrr, vcDiscardAssignStepCont_some]
    refine ⟨rfl, Val.noConfusion, ?_⟩
    dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.usualArith .u32 .u32 = .u32 from rfl]
    dsimp only [valIntNum, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.valAsInt?, Sem.ofIntCast, vcBindVal]
    simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    have hbv_ofInt : ∀ x : BVU32, BitVec.ofInt IntKind.u32.bits (x.toNat : Int) = x := fun x => by
      rw [BitVec.ofInt_natCast]
      exact BitVec.eq_of_toNat_eq (by simp only [IntKind.bits, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simpa [IntKind.bits] using x.isLt))
    have h1_32 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt = (1 : BVU32) := by decide
    let res1 : BVU32 := res ||| (code &&& (1 : BVU32))
    have hres1_toNat : res1.toNat = res.toNat + code.toNat % 2 := by
      dsimp only [res1]
      rw [BitVec.toNat_or, BitVec.toNat_and, show (1 : BVU32).toNat = 1 from rfl,
        Nat.and_one_is_mod, hres_eq]
      rcases Nat.mod_two_eq_zero_or_one code.toNat with h0 | h1m
      · simp [h0]
      · rw [h1m]
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ i =>
          have h1b : Nat.testBit 1 (i + 1) = false := by
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hgt : 1 < 2 ^ (i + 1) := by
              have hle : 2 ^ 1 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            rw [Nat.div_eq_of_lt hgt]; decide
          rw [Nat.testBit_or, h1b, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
          congr 1; omega
    rw [hbv_ofInt code, h1_32, hbv_ofInt res, hbv_ofInt (code &&& (1 : BVU32)), hbv_ofInt res1]
    refine ⟨trivial, ⟨res1, rfl⟩, fun bv1 hbv1 => ?_⟩
    subst hbv1
    let r2 := r1.set "res" (.int .u32 res1) (.int .u32)
    have hrr2 : r2.lookup "res" = some (.int .u32 res1, .int .u32) := RegEnv.lookup_set_eq _ hrr
    have hrc2 : r2.lookup "code" = some (.int .u32 code, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hrc
    have hrl2 : r2.lookup "len" = some (.int .i32 len, .int .i32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hrl
    -- 2. `code >>= 1, res <<= 1;`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
    rw [vcExprDiscard_assign_var_mk, hrc2, vcDiscardAssignVarCont_some, vcExprR_lit_mk]
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    rw [hrc2, vcDiscardAssignStepCont_some]
    refine ⟨rfl, Val.noConfusion, ?_⟩
    dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.promote .u32 = .u32 from rfl]
    dsimp only [valIntNum, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.valAsInt?, Sem.ofIntCast, vcBindVal]
    simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    have h1n : (BitVec.ofInt IntKind.i32.bits 1).toInt.toNat = 1 := by decide
    let code2 : BVU32 := code >>> 1
    have hcode2_toNat : code2.toNat = c0.toNat / 2 ^ (j + 1) := by
      have h1 : code2.toNat = code.toNat / 2 := by
        dsimp only [code2]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [h1, hcode_eq, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [hbv_ofInt code, h1n, hbv_ofInt code2]
    refine ⟨⟨by decide, by decide⟩, ⟨code2, rfl⟩, fun bv2 hbv2 => ?_⟩
    subst hbv2
    let r3 := r2.set "code" (.int .u32 code2) (.int .u32)
    have hrr3 : r3.lookup "res" = some (.int .u32 res1, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hrr2
    have hrc3 : r3.lookup "code" = some (.int .u32 code2, .int .u32) := RegEnv.lookup_set_eq _ hrc2
    have hrl3 : r3.lookup "len" = some (.int .i32 len, .int .i32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hrl2
    -- `res <<= 1`
    rw [vcExprDiscard_assign_var_mk, hrr3, vcDiscardAssignVarCont_some, vcExprR_lit_mk]
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    rw [hrr3, vcDiscardAssignStepCont_some]
    refine ⟨rfl, Val.noConfusion, ?_⟩
    dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.promote .u32 = .u32 from rfl]
    dsimp only [valIntNum, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.valAsInt?, Sem.ofIntCast, vcBindVal]
    simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    let res2 : BVU32 := res1 <<< 1
    have hrev_lt : revBits c0.toNat (j + 1) < 2 ^ (j + 1) := revBits_lt _ _
    have hj1_le : j + 1 ≤ 31 := by omega
    have hpow_le : 2 ^ (j + 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hj1_le
    have hres1_eq : res1.toNat = revBits c0.toNat (j + 1) := by
      rw [hres1_toNat, hres_eq, hcode_eq, revBits]
    have hres2_toNat : res2.toNat = 2 * revBits c0.toNat (j + 1) := by
      have h2lt : 2 * revBits c0.toNat (j + 1) < 2 ^ 32 := by
        have h31 : 2 * 2 ^ 31 = 2 ^ 32 := by decide
        omega
      dsimp only [res2]
      rw [BitVec.toNat_shiftLeft, hres1_eq, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
      dsimp only [IntKind.bits]
      exact Nat.mod_eq_of_lt h2lt
    rw [hbv_ofInt res1, h1n, hbv_ofInt res2]
    refine ⟨⟨by decide, by decide⟩, ⟨res2, rfl⟩, fun bv3 hbv3 => ?_⟩
    subst hbv3
    let r4 := r3.set "res" (.int .u32 res2) (.int .u32)
    have hrr4 : r4.lookup "res" = some (.int .u32 res2, .int .u32) := RegEnv.lookup_set_eq _ hrr3
    have hrc4 : r4.lookup "code" = some (.int .u32 code2, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hrc3
    have hrl4 : r4.lookup "len" = some (.int .i32 len, .int .i32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hrl3
    dsimp only [SymState.exitBlock]
    simp only [hreg_len, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    -- Condition: `--len > 0`
    rw [vcExprR_binary_mk, vcExprR_incDec_var_mk, hrl4]
    refine ⟨List.not_mem_nil, Val.noConfusion, by decide, ?_⟩
    dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
    dsimp only [valIntNum, Sem.ofIntExact, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
    simp only [IntKind.signed, ↓reduceIte]
    have hm1 : (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 := by decide
    have hlen_ofInt : BitVec.ofInt IntKind.i32.bits len.toInt = len := BitVec.ofInt_toInt
    have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
    have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
    rw [hlen_ofInt, hm1, hm1, hmin32, hmax32]
    have hsub_in : -2147483648 ≤ len.toInt + -1 ∧ len.toInt + -1 ≤ 2147483647 := by omega
    rw [decide_eq_true hsub_in.1, decide_eq_true hsub_in.2]
    refine ⟨fun _ => rfl, ?_⟩
    dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?,
      Sem.ofIntCast, valIntNum, vcBindVal]
    simp only [IntKind.signed, ↓reduceIte]
    let len2 : BV32 := len + BitVec.ofInt IntKind.i32.bits (-1)
    have hlen2_toInt : len2.toInt = len.toInt - 1 := by
      have heq : len2 = BitVec.ofInt IntKind.i32.bits (len.toInt + -1) := by
        dsimp only [len2]; rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
      rw [heq]; simp only [IntKind.bits, BitVec.toInt_ofInt]
      have hlo : -((2 ^ 32 : Nat) : Int) / 2 ≤ len.toInt + -1 := by omega
      have hhi : len.toInt + -1 < ((2 ^ 32 : Nat) : Int) / 2 := by omega
      exact Int.bmod_eq_of_le hlo hhi
    rw [show len + BitVec.ofInt IntKind.i32.bits (-1) = len2 from rfl, BitVec.ofInt_toInt]
    refine ⟨⟨len2, rfl⟩, fun bv4 hbv4 => ?_⟩
    subst hbv4
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
    dsimp only [valIntNum, vcBranch, vcTruthy]
    simp only [↓reduceIte]
    rw [BitVec.ofInt_toInt, show (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toInt = 0 from by decide]
    let r5 := r4.set "len" (.int .i32 len2) (.int .i32)
    have hrr5 : r5.lookup "res" = some (.int .u32 res2, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hrr4
    have hrc5 : r5.lookup "code" = some (.int .u32 code2, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hrc4
    have hrl5 : r5.lookup "len" = some (.int .i32 len2, .int .i32) := RegEnv.lookup_set_eq _ hrl4
    refine ⟨trivial, ?_⟩
    by_cases hpos : 0 < len2.toInt
    · rw [cmpOrd_gt_true hpos, show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
      have hm_eq : biReverseMeas { regs := r5, stack := [], mem := m, os := os } = len2.toInt.toNat := by
        simp [biReverseMeas, hrl5]
      obtain ⟨hlt_m, h1_m, hle_m, hsum_m⟩ := biReverse_step_arith hlen_1 hlen_le hj_sum hlen2_toInt hpos
      refine ⟨?_, c0, code2, res2, l0, len2, j + 1,
        rfl, rfl, hrc5, hrl5, hrr5, rfl, rfl, rfl,
        hl0_1, hl0_31, h1_m, hle_m, hsum_m, hcode2_toNat, hres2_toNat, hm_eq⟩
      change biReverseMeas { regs := r5, stack := [], mem := m, os := os } < n
      rw [hm_eq, hn_eq]; exact hlt_m
    · rw [cmpOrd_gt_false hpos, show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
      -- Loop exit: `return res >> 1;`
      have hj1_eq : j + 1 = l0.toInt.toNat := biReverse_exit_arith hlen_1 hj_sum hlen2_toInt hpos
      rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_binary_mk,
        vcExprR_var_mk, hrr5, vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_lit_mk]
      dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
      rw [show IntKind.promote .u32 = .u32 from rfl]
      dsimp only [valIntNum, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
        Sem.valAsInt?, Sem.ofIntCast]
      simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨by decide, by decide⟩, ?_⟩
      dsimp only [SymState.exitFn]
      simp only [List.map_nil, freeStack_nil]
      refine ⟨MemBlocksUnchanged.refl m, trivial, c0, l0, rfl, ?_⟩
      apply congrArg (Val.int .u32)
      apply BitVec.eq_of_toNat_eq
      have hrev_lt32 : revBits c0.toNat l0.toInt.toNat < 2 ^ 32 := by
        have h1 := revBits_lt c0.toNat l0.toInt.toNat
        have h2 : 2 ^ l0.toInt.toNat ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ 31 < 2 ^ 32 := by decide
        exact Nat.lt_trans (Nat.lt_of_lt_of_le h1 h2) h3
      rw [hbv_ofInt res2, h1n, hbv_ofInt (res2 >>> 1), BitVec.toNat_ushiftRight]
      change res2.toNat >>> 1 = (BitVec.ofNat 32 (revBits c0.toNat l0.toInt.toNat)).toNat
      rw [BitVec.toNat_ofNat, hres2_toNat, hj1_eq,
        Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mul_div_right _ (by decide),
        Nat.mod_eq_of_lt hrev_lt32]

noncomputable def biReverseSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_bi_reverse BiReversePre
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ BiReverseRet args rv) :=
  FrozenCallSpec.of_vcFn_ro (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_bi_reverse biReverseAnn BiReversePre BiReverseRet
    h.prog_fns_bi_reverse biReverseAnn_erase
    (fun p hp => by simp [treesTU_fn_bi_reverse] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl)
    (fun _ hp => hp)
    (biReverse_vcFn h userExt)

/-! ### 3.2 `tr_static_init` -/

private def trStaticInitAnn : AnnStmt :=
  annotateCStmt {} treesTU_fn_tr_static_init.body

private theorem trStaticInitAnn_erase :
    trStaticInitAnn.erase = treesTU_fn_tr_static_init.body :=
  erase_annotateCStmt {} treesTU_fn_tr_static_init.body

theorem trStaticInit_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_tr_static_init trStaticInitAnn
      (fun _ _ args => args = [])
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ args = [] ∧ rv = .void) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ rfl
  dsimp only [treesTU_fn_tr_static_init, trStaticInitAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_nil_mk]
  dsimp only [SymState.exitBlock, SymState.exitFn]
  simp only [List.map_nil, freeStack_nil]
  exact ⟨MemBlocksUnchanged.refl m, trivial, trivial, trivial⟩

noncomputable def trStaticInitSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_tr_static_init
      (fun _ _ args => args = [])
      (fun m os args rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ args = [] ∧ rv = .void) :=
  FrozenCallSpec.of_vcFn_ro (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_tr_static_init trStaticInitAnn
    (fun _ _ args => args = []) (fun args rv => args = [] ∧ rv = .void)
    h.prog_fns_tr_static_init trStaticInitAnn_erase
    (fun _ hp => by simp [treesTU_fn_tr_static_init] at hp)
    (Or.inr ⟨rfl, fun _ _ hp => hp.2⟩)
    (fun _ hp => hp)
    (trStaticInit_vcFn h userExt)

/-! ### 3.3 `bi_flush` -/

def BiFlushPre (prog : Prog) (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ (stBid pbufBid : BlockId) (pbsz pend : Nat) (biBuf : BV16) (biValid : Nat),
    args = [.ptr stBid 0] ∧
    stBid ≠ pbufBid ∧
    StructAt prog.tags m stBid 0 internalStateSchema true FieldVals.empty ∧
    Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0) ∧
    Sem.readVal prog.tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) ∧
    Sem.readVal prog.tags m stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf) ∧
    Sem.readVal prog.tags m stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int))) ∧
    (∃ blk, m.blocks pbufBid = some blk ∧ blk.perm = .rw ∧ pbsz ≤ blk.size) ∧
    pend ≤ pbsz ∧ biValid ≤ 16 ∧
    (16 ≤ biValid → pend + 2 ≤ pbsz) ∧
    (8 ≤ biValid → pend + 1 ≤ pbsz)

def BiFlushPost (prog : Prog) (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧
  ∃ (stBid pbufBid : BlockId) (pbsz pend : Nat) (biBuf : BV16) (biValid : Nat) (biBuf' : BV16),
    args = [.ptr stBid 0] ∧
    Sem.readVal prog.tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) ∧
    Sem.readVal prog.tags m stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf) ∧
    Sem.readVal prog.tags m stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int))) ∧
    biValid ≤ 16 ∧
    (biValid < 8 → biBuf' = biBuf) ∧
    BitStreamHeap prog.tags m os m' os' stBid pbufBid pbsz pend
      (pend + (if biValid = 16 then 2 else if 8 ≤ biValid then 1 else 0))
      biBuf'
      (if biValid = 16 then 0 else if 8 ≤ biValid then biValid - 8 else biValid)
      ["bi_buf", "bi_valid", "pending"]

private def biFlushAnn : AnnStmt :=
  annotateCStmt {} treesTU_fn_bi_flush.body

private theorem biFlushAnn_erase :
    biFlushAnn.erase = treesTU_fn_bi_flush.body :=
  erase_annotateCStmt {} treesTU_fn_bi_flush.body

theorem biFlush_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_bi_flush biFlushAnn (BiFlushPre prog) (BiFlushPost prog) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hne, hs0, hpb, hpend, hbb, hbv,
    hpblk, hple, hbv16, h16, h8⟩
  have sh := BitStreamHeap.init (os := os) hne hs0 hpb hpend hbb hbv hpblk hple hbv16
  dsimp only [treesTU_fn_bi_flush, biFlushAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk]
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_var_structAt rfl (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_valid (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
  dsimp only [valIntNum, vcBranch, vcTruthy]
  simp only [IntKind.signed, ↓reduceIte]
  have hbv_toInt : (BitVec.ofInt IntKind.i32.bits (biValid : Int)).toInt = (biValid : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hbv_toInt, hbv_toInt, show (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 16).toInt).toInt = 16 from by decide]
  refine ⟨trivial, ?_⟩
  by_cases hbv_eq16 : biValid = 16
  · subst hbv_eq16
    rw [show Sem.cmpOrd .eq ((16 : Nat) : Int) 16 = true from rfl,
      show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine sh.vc_put_short_bi_buf rfl (h16 (Nat.le_refl _)) (fun m1 sh1 => ?_)
    dsimp only; rw [vcStmtListGen_cons_mk]
    refine sh1.vc_write_bi_buf rfl (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, .i32, _, rfl⟩) (fun m2 biBuf2 sh2 => ?_)
    dsimp only; rw [vcStmtListGen_singleton_mk]
    refine sh2.vc_write_bi_valid rfl (biValid' := 0) (by omega) (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl⟩) (fun m3 sh3 => ?_)
    dsimp only [SymState.exitBlock, SymState.exitFn]
    simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    refine ⟨rfl, rfl, stBid, pbufBid, pbsz, pend, biBuf, 16, biBuf2, rfl, hpend, hbb, hbv,
      by omega, fun hc => by omega, ?_⟩
    simpa using sh3.widen_written (fun w hw => by simp at hw ⊢; rcases hw with rfl | rfl | rfl <;> simp)
  · rw [cmpOrd_eq_false (by omega : (biValid : Int) ≠ 16), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_var_structAt rfl (by decide) List.not_mem_nil rfl rfl sh.sAt
      fd_bi_valid (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
    dsimp only [valIntNum, vcBranch, vcTruthy]
    simp only [IntKind.signed, ↓reduceIte]
    rw [hbv_toInt, hbv_toInt, show (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt).toInt = 8 from by decide]
    refine ⟨trivial, ?_⟩
    by_cases hbv_ge8 : 8 ≤ biValid
    · rw [cmpOrd_ge_true (by omega : (8 : Int) ≤ (biValid : Int)), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
      refine sh.vc_put_byte rfl (by have := h8 hbv_ge8; omega) (fun m1 _ hs1 => ?_) (fun m1 sh1 => ?_)
      · rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_cast_mk]
        refine vcExprR_arrow_var_structAt rfl (by decide) List.not_mem_nil rfl rfl hs1
          fd_bi_buf (by decide)
          (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; right
            dsimp only; rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
            rw [int64_ofInt_toInt (by omega) (by omega), int64_ofInt_toInt (by omega) (by omega)]; omega)
          (by vc_field_vals_tac) ?_
        dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast]
        exact ⟨rfl, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact sh.hne, .u8, _, rfl⟩
      · dsimp only; rw [vcStmtListGen_cons_mk]
        refine sh1.vc_shrEq_bi_buf_8 rfl (fun m2 biBuf2 sh2 => ?_)
        dsimp only; rw [vcStmtListGen_singleton_mk]
        refine sh2.vc_addSubEq_bi_valid rfl rfl (Or.inr ⟨rfl, by omega⟩) (biValid' := biValid - 8)
          (by omega) (delta := 8) (by omega) (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun m3 sh3 => ?_)
        dsimp only [SymState.exitBlock, SymState.exitFn]
        simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        refine ⟨rfl, rfl, stBid, pbufBid, pbsz, pend, biBuf, biValid, biBuf2, rfl, hpend, hbb, hbv,
          hbv16, fun hc => by omega, ?_⟩
        simp only [hbv_eq16, hbv_ge8, ↓reduceIte]
        exact sh3.widen_written (fun w hw => by simp at hw ⊢; rcases hw with rfl | rfl | rfl <;> simp)
    · rw [cmpOrd_ge_false (by omega : ¬ (8 : Int) ≤ (biValid : Int)), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      dsimp only [SymState.exitBlock, SymState.exitFn]
      simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
      refine ⟨rfl, rfl, stBid, pbufBid, pbsz, pend, biBuf, biValid, biBuf, rfl, hpend, hbb, hbv,
        hbv16, fun _ => rfl, ?_⟩
      simp only [hbv_eq16, hbv_ge8, ↓reduceIte, Nat.add_zero]
      exact sh.widen_written (fun _ h => by cases h)

theorem BitStreamHeap.of_mem_ext {tags : TypeEnv} {mInit m1 m2 : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String}
    (sh : BitStreamHeap tags mInit osInit m1 os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hnb : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b) :
    BitStreamHeap tags mInit osInit m2 os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt :=
  ⟨sh.hne,
   ⟨Nat.le_trans sh.eff.1 hnb, sh.eff.2.1,
    fun b hs hnt hnm hnf => (hblks b).trans (sh.eff.2.2.1 b hs hnt hnm hnf),
    fun b blk hb htm hnf => by
      obtain ⟨blk', hb', hm, hout⟩ := sh.eff.2.2.2.1 b blk hb htm hnf
      exact ⟨blk', (hblks b).trans hb', hm, hout⟩,
    fun b hf => by
      obtain ⟨blk0, hb0, hk0, hn⟩ := sh.eff.2.2.2.2.1 b hf
      exact ⟨blk0, hb0, hk0, (hblks b).trans hn⟩,
    fun b blk hn hs => by
      obtain ⟨h1, h2, h3⟩ := sh.eff.2.2.2.2.2 b blk hn ((hblks b).symm.trans hs)
      exact ⟨h1, Nat.lt_of_lt_of_le h2 hnb, h3⟩⟩,
   sh.sAt.of_blocks_eq (hblks stBid),
   fun s0 s1 h0 h1 => sh.stBytes s0 s1 h0 ((hblks stBid).symm.trans h1),
   by rcases sh.pbufBlk with ⟨blk, hb, hrw, hsz, hcon⟩; exact ⟨blk, (hblks pbufBid).trans hb, hrw, hsz, hcon⟩,
   sh.pendMono, sh.pendLe, sh.pbszLt, sh.bvLe⟩

theorem BitStreamHeap.dropBlks_step {tags : TypeEnv} {m_clean m m_after : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hst_not : stBid ∉ bs) (hpbuf_not : pbufBid ∉ bs)
    (sh : BitStreamHeap tags m osInit m_after os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt) :
    BitStreamHeap tags m_clean osInit (dropBlks m_after bs) os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt := by
  have heff_drop := sh.eff.post_drop hslot (fun _ _ h => h)
  have hst_m : m.blocks stBid = m_clean.blocks stBid := hslot.agree stBid hst_not
  have hst_d : (dropBlks m_after bs).blocks stBid = m_after.blocks stBid :=
    dropBlks_blocks_not_mem m_after bs hst_not
  have hpbuf_d : (dropBlks m_after bs).blocks pbufBid = m_after.blocks pbufBid :=
    dropBlks_blocks_not_mem m_after bs hpbuf_not
  refine ⟨sh.hne, heff_drop, sh.sAt.of_blocks_eq hst_d,
    fun s0 s1 h0 h1 => sh.stBytes s0 s1 (hst_m.trans h0) (hst_d.symm.trans h1),
    by rcases sh.pbufBlk with ⟨blk, hb, hrw, hsz, hcon⟩; exact ⟨blk, hpbuf_d.trans hb, hrw, hsz, hcon⟩,
    sh.pendMono, sh.pendLe, sh.pbszLt, sh.bvLe⟩

noncomputable def biFlushSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_bi_flush (BiFlushPre prog) (BiFlushPost prog) := by
  refine FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_bi_flush biFlushAnn (BiFlushPre prog) (BiFlushPost prog)
    h.prog_fns_bi_flush biFlushAnn_erase
    (fun p hp => by simp [treesTU_fn_bi_flush] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (biFlush_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hne, hs0, hpb, hpend, hbb, hbv, ⟨pblk, hpblk, _⟩, _⟩
      ⟨_, _, stBid', pbufBid', pbsz', pend', biBuf', biValid', biBuf'', harg, _, _, _, _, _, sh⟩
    injection harg with hptr _; injection hptr with hsb _; rcases hsb with rfl
    have hst_not : stBid ∉ bs := hslot.not_mem_of_some hs0.blk_some.choose_spec
    have hpbuf_not : pbufBid ∉ bs := hslot.not_mem_of_some hpblk
    have hst_eq := hslot.agree stBid hst_not
    have hpb_m := (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb
    have hpb' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_eq : pbufBid' = pbufBid := by
      obtain ⟨s0, hs0b⟩ := hs0.blk_some
      have hs_m : m.blocks stBid = some s0 := hst_eq.trans hs0b
      have hpb_init : Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
          some (.ptr pbufBid' 0) := by
        have := sh.readVal_st_unchanged_range hs_m (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
          (fun i hi => outsideStFields_of_bitStream
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl <;> simp)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
        rw [← this]; simpa using hpb'
      have heq := hpb_init.symm.trans hpb_m; injection heq with hp; exact (Val.ptr.inj hp).1
    rcases hpb_eq.symm with rfl
    refine ⟨[], fun b => b = stBid ∨ b = pbufBid, fun _ => False, fun _ => False, sh.eff_blocks_both,
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => by rcases h with h1 | h2; exact hst_not (h1 ▸ hx); exact hpbuf_not (h2 ▸ hx)⟩⟩
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks ⟨hrv, hos, stBid, pbufBid, pbsz, pend, biBuf, biValid, biBuf',
      harg, hpend, hbb, hbv, hbv16, h8, sh⟩
    exact ⟨hrv, hos, stBid, pbufBid, pbsz, pend, biBuf, biValid, biBuf', harg, hpend, hbb, hbv, hbv16, h8,
      sh.of_mem_ext hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hne, hs0, hpb, hpend, hbb, hbv,
        ⟨pblk, hpblk, hprw, hpsz⟩, hple, hbv16, h16, h8⟩
    have hst_eq := hslot.agree stBid (hslot.not_mem_of_some hs0.blk_some.choose_spec)
    have hpb_eq := hslot.agree pbufBid (hslot.not_mem_of_some hpblk)
    exact ⟨stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hne, hs0.of_blocks_eq hst_eq,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpend,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hbb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hbv,
      ⟨pblk, hpb_eq.trans hpblk, hprw, hpsz⟩, hple, hbv16, h16, h8⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hne, hs0, hpb, hpend, hbb, hbv, ⟨pblk, hpblk, _⟩, _⟩
      ⟨hrv, hos, stBid', pbufBid', pbsz', pend', biBuf', biValid', biBuf'', harg, hpend', hbb', hbv', hbv16', h8', sh⟩
    injection harg with hptr _; injection hptr with hsb _; rcases hsb with rfl
    have hst_not : stBid ∉ bs := hslot.not_mem_of_some hs0.blk_some.choose_spec
    have hpbuf_not : pbufBid ∉ bs := hslot.not_mem_of_some hpblk
    have hst_eq := hslot.agree stBid hst_not
    have hpb_eq : pbufBid' = pbufBid := by
      have hpb_m := (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb
      have hpb' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
      obtain ⟨s0, hs0b⟩ := hs0.blk_some
      have hs_m : m.blocks stBid = some s0 := hst_eq.trans hs0b
      have hpb_init : Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
          some (.ptr pbufBid' 0) := by
        have := sh.readVal_st_unchanged_range hs_m (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
          (fun i hi => outsideStFields_of_bitStream
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl <;> simp)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
        rw [← this]; simpa using hpb'
      have heq := hpb_init.symm.trans hpb_m; injection heq with hp; exact (Val.ptr.inj hp).1
    rcases hpb_eq.symm with rfl
    exact ⟨hrv, hos, stBid, pbufBid, pbsz', pend', biBuf', biValid', biBuf'', rfl,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hpend',
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hbb',
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hbv',
      hbv16', h8', sh.dropBlks_step hslot hst_not hpbuf_not⟩

/-! ### 3.3b `BitStreamHeap` Composition, `DeflateStateInvCore` Extractor & `ct_data` Field Reader -/

theorem BitStreamHeap.trans {tags : TypeEnv} {m0 m1 m2 : Mem} {os0 os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend1 pend2 : Nat}
    {biBuf1 biBuf2 : BV16} {biValid1 biValid2 : Nat} {w1 w2 : List String}
    (sh1 : BitStreamHeap tags m0 os0 m1 os stBid pbufBid pbsz pend0 pend1 biBuf1 biValid1 w1)
    (sh2 : BitStreamHeap tags m1 os m2 os stBid pbufBid pbsz pend1 pend2 biBuf2 biValid2 w2) :
    BitStreamHeap tags m0 os0 m2 os stBid pbufBid pbsz pend0 pend2 biBuf2 biValid2 (w1 ++ w2) := by
  have hp01 := sh1.pendMono
  have hp12 := sh2.pendMono
  have heff : LocalEffect m0 m2 os0 os
      (if pend0 = pend2 then [(stBid, 0, 5968)] else [(stBid, 0, 5968), (pbufBid, pend0, pend2)])
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    have ht0 := sh1.eff.trans sh2.eff
    have hf_eq : (fun b => False ∨ False ∧ (m0.blocks b).isSome = true) = (fun _ => False) :=
      funext fun _ => propext ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> exact h, False.elim⟩
    have ht := hf_eq ▸ ht0
    by_cases h02 : pend0 = pend2
    · have h01 : pend0 = pend1 := by omega
      have h12 : pend1 = pend2 := by omega
      simp only [h02, h12, ↓reduceIte] at ht
      simp only [h02, ↓reduceIte]
      exact ht.mono
        (fun x i hin => by
          rcases hin with ⟨r, hr, hrb, h1, h2⟩
          simp only [List.mem_append, List.mem_singleton] at hr
          rcases hr with rfl | rfl <;> exact ⟨(stBid, 0, 5968), .head _, hrb, h1, h2⟩)
        (fun x htb => by
          rcases htb with ⟨r, hr, hrb⟩
          simp only [List.mem_append, List.mem_singleton] at hr
          rcases hr with rfl | rfl <;> exact ⟨(stBid, 0, 5968), .head _, hrb⟩)
        (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact False.elim h)
        (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact False.elim h)
    · simp only [h02, ↓reduceIte]
      refine ht.mono ?_ ?_
        (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact False.elim h)
        (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact False.elim h)
      · intro x i ⟨r, hr, hrb, h1, h2⟩
        rcases List.mem_append.mp hr with hr1 | hr2
        · by_cases h01 : pend0 = pend1
          · simp only [h01, ↓reduceIte, List.mem_singleton] at hr1; subst hr1
            exact ⟨(stBid, 0, 5968), .head _, hrb, h1, h2⟩
          · simp only [h01, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr1
            rcases hr1 with rfl | rfl
            · exact ⟨(stBid, 0, 5968), .head _, hrb, h1, h2⟩
            · exact ⟨(pbufBid, pend0, pend2), .tail _ (.head _), hrb, h1, by dsimp only at h2 ⊢; omega⟩
        · by_cases h12 : pend1 = pend2
          · simp only [h12, ↓reduceIte, List.mem_singleton] at hr2; subst hr2
            exact ⟨(stBid, 0, 5968), .head _, hrb, h1, h2⟩
          · simp only [h12, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr2
            rcases hr2 with rfl | rfl
            · exact ⟨(stBid, 0, 5968), .head _, hrb, h1, h2⟩
            · exact ⟨(pbufBid, pend0, pend2), .tail _ (.head _), hrb, by dsimp only at h1 ⊢; omega, h2⟩
      · intro x ⟨r, hr, hrb⟩
        rcases List.mem_append.mp hr with hr1 | hr2
        · by_cases h01 : pend0 = pend1
          · simp only [h01, ↓reduceIte, List.mem_singleton] at hr1; subst hr1
            exact ⟨(stBid, 0, 5968), .head _, hrb⟩
          · simp only [h01, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr1
            rcases hr1 with rfl | rfl
            · exact ⟨(stBid, 0, 5968), .head _, hrb⟩
            · exact ⟨(pbufBid, pend0, pend2), .tail _ (.head _), hrb⟩
        · by_cases h12 : pend1 = pend2
          · simp only [h12, ↓reduceIte, List.mem_singleton] at hr2; subst hr2
            exact ⟨(stBid, 0, 5968), .head _, hrb⟩
          · simp only [h12, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr2
            rcases hr2 with rfl | rfl
            · exact ⟨(stBid, 0, 5968), .head _, hrb⟩
            · exact ⟨(pbufBid, pend0, pend2), .tail _ (.head _), hrb⟩
  refine ⟨sh1.hne, heff, sh2.sAt, ?_, ?_, by omega, sh2.pendLe, sh2.pbszLt, sh2.bvLe⟩
  · intro s0 s2 h0 h2 off hout
    obtain ⟨s1, hs1⟩ := sh1.sAt.blk_some
    rw [sh2.stBytes s1 s2 hs1 h2 off (fun f hf hfw => hout f hf (List.mem_append_right _ hfw))]
    exact sh1.stBytes s0 s1 h0 hs1 off (fun f hf hfw => hout f hf (List.mem_append_left _ hfw))
  · rcases sh1.pbufBlk with ⟨pb1, hpb1, _, _, hcon1⟩
    rcases sh2.pbufBlk with ⟨pb2, hpb2, hrw2, hsz2, hcon2⟩
    refine ⟨pb2, hpb2, hrw2, hsz2, fun i hi1 hi2 => ?_⟩
    by_cases hi_lt : i < pend1
    · by_cases h12 : pend1 = pend2
      · have he2 := sh2.eff; simp only [h12, ↓reduceIte] at he2
        have hpeq : m2.blocks pbufBid = m1.blocks pbufBid :=
          he2.2.2.1 pbufBid (by simp [hpb1])
            (fun ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact sh1.hne hrb) id id
        rw [hpb2, hpb1, Option.some.injEq] at hpeq; subst hpeq
        exact hcon1 i hi1 hi_lt
      · have he2 := sh2.eff; simp only [h12, ↓reduceIte] at he2
        obtain ⟨pb2', hpb2', _, hout2⟩ := he2.2.2.2.1 pbufBid pb1 hpb1
          (Or.inl ⟨(pbufBid, pend1, pend2), .tail _ (.head _), rfl⟩) id
        rw [hpb2, Option.some.injEq] at hpb2'; subst pb2'
        have hnot : ¬ InMutRanges [(stBid, 0, 5968), (pbufBid, pend1, pend2)] pbufBid i := by
          rintro ⟨r, hr, hrb, ha, _⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact sh1.hne hrb
          · dsimp only at ha; omega
        rw [hout2 id i hnot]; exact hcon1 i hi1 hi_lt
    · exact hcon2 i (by omega) hi2

theorem BitStreamHeap.with_pbsz {tags : TypeEnv} {m0 m : Mem} {os0 os : OSState}
    {stBid pbufBid : BlockId} {pbsz pbsz' pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String}
    (sh : BitStreamHeap tags m0 os0 m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    {pblk0 : Block} (hp0 : m0.blocks pbufBid = some pblk0)
    (hple : pend ≤ pbsz') (hpsz : pbsz' ≤ pblk0.size) (hlt : pbsz' < 2 ^ 63) :
    BitStreamHeap tags m0 os0 m os stBid pbufBid pbsz' pend0 pend biBuf biValid writtenSt := by
  rcases sh.pbufBlk with ⟨pb, hpb, hrw, _, hcon⟩
  have hsz_eq : pb.size = pblk0.size := by
    obtain ⟨pb', hpb', hmeta, _⟩ := sh.eff_blocks_both.2.2.2.1 pbufBid pblk0 hp0 (Or.inr (Or.inr rfl)) id
    rw [hpb, Option.some.injEq] at hpb'; subst hpb'; exact hmeta.1
  exact ⟨sh.hne, sh.eff, sh.sAt, sh.stBytes, ⟨pb, hpb, hrw, hsz_eq ▸ hpsz, hcon⟩,
    sh.pendMono, hple, hlt, sh.bvLe⟩

theorem BitStreamHeap.framePreserved {tags : TypeEnv} {m0 m : Mem} {os0 os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {allowed : BlockId → Prop}
    (sh : BitStreamHeap tags m0 os0 m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsub : ∀ b, (b = stBid ∨ (pend0 < pend ∧ b = pbufBid)) → allowed b) :
    FramePreserved m0 m allowed :=
  LocalEffect.to_framePreserved sh.eff_blocks
    (fun b _ hna => ⟨fun ht => touchesBlock_nil b ht, fun h => hna (hsub b h), id⟩)
    (fun _ _ _ => id)

theorem BitStreamHeap.stackPostPreserved {tags : TypeEnv} {m0 m : Mem} {os0 os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String}
    (sh : BitStreamHeap tags m0 os0 m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hstHeap : ∃ sb, m0.blocks stBid = some sb ∧ sb.kind = .heap)
    (hpbHeap : ∃ pb, m0.blocks pbufBid = some pb ∧ pb.kind = .heap) :
    StackPostPreserved m0 m (fun _ => False) := by
  have he := sh.eff_blocks_both
  rcases hstHeap with ⟨sb, hsb, hsk⟩
  rcases hpbHeap with ⟨pb, hpb, hpk⟩
  refine ⟨he.1, fun b blk hb hk => ?_⟩
  have hne1 : b ≠ stBid := by intro h; subst h; rw [hb] at hsb; cases hsb; rw [hk] at hsk; cases hsk
  have hne2 : b ≠ pbufBid := by intro h; subst h; rw [hb] at hpb; cases hpb; rw [hk] at hpk; cases hpk
  have hbeq : m.blocks b = m0.blocks b :=
    he.2.2.1 b (by simp [hb]) (fun ht => touchesBlock_nil b ht)
      (fun h => by rcases h with h1 | h2; exact hne1 h1; exact hne2 h2) id
  exact ⟨fun _ => hbeq.trans hb, ⟨blk, hbeq.trans hb, hk⟩⟩

theorem localEffect_of_mem_ext {m0 m1 m2 : Mem} {os0 os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : LocalEffect m0 m1 os0 os mr mb a f)
    (hnb : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b) :
    LocalEffect m0 m2 os0 os mr mb a f :=
  ⟨Nat.le_trans heff.1 hnb, heff.2.1,
   fun b hs hnt hnm hnf => (hblks b).trans (heff.2.2.1 b hs hnt hnm hnf),
   fun b blk hb htm hnf => by
     obtain ⟨blk', hb', hm, hout⟩ := heff.2.2.2.1 b blk hb htm hnf
     exact ⟨blk', (hblks b).trans hb', hm, hout⟩,
   fun b hf => by
     obtain ⟨blk0, hb0, hk0, hn⟩ := heff.2.2.2.2.1 b hf
     exact ⟨blk0, hb0, hk0, (hblks b).trans hn⟩,
   fun b blk hn hs => by
     obtain ⟨h1, h2, h3⟩ := heff.2.2.2.2.2 b blk hn ((hblks b).symm.trans hs)
     exact ⟨h1, Nat.lt_of_lt_of_le h2 hnb, h3⟩⟩

theorem BitStreamHeap.noHeapLeak {tags : TypeEnv} {m0 m : Mem} {os0 os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String}
    (sh : BitStreamHeap tags m0 os0 m os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt) :
    NoHeapLeak m0 m (fun _ => False) := by
  have he := sh.eff_blocks_both
  intro b blk hb hk
  cases hb0 : m0.blocks b with
  | some blk0 => exact Or.inl (by simp)
  | none =>
    exfalso
    obtain ⟨_, _, hkind⟩ := he.2.2.2.2.2 b blk hb0 hb
    rcases hkind with ⟨hs, _⟩ | ⟨hf, _, _⟩
    · rw [hk] at hs; cases hs
    · exact False.elim hf

theorem localEffect_tighten_of_framePreserved {m m' : Mem} {os os' : OSState}
    {mb1 mb2 : BlockId → Prop}
    (heff : LocalEffect m m' os os' [] mb1 (fun _ => False) (fun _ => False))
    (hfp : FramePreserved m m' mb2) :
    LocalEffect m m' os os' [] mb2 (fun _ => False) (fun _ => False) := by
  refine ⟨heff.1, heff.2.1, ?_, ?_, heff.2.2.2.2.1, heff.2.2.2.2.2⟩
  · intro b hs _ hnm _; exact hfp.1 b hs hnm
  · intro b blk hb htm _
    rcases htm with ht | hmb2
    · exact False.elim (touchesBlock_nil b ht)
    · by_cases hmb1 : mb1 b
      · obtain ⟨blk', hb', hm, _⟩ := heff.2.2.2.1 b blk hb (Or.inr hmb1) id
        exact ⟨blk', hb', hm, fun hne => False.elim (hne hmb2)⟩
      · have hbeq := heff.2.2.1 b (by simp [hb]) (fun ht => touchesBlock_nil b ht) hmb1 id
        exact ⟨blk, hbeq.trans hb, BlockMetaEq.refl blk, fun hne => False.elim (hne hmb2)⟩

theorem BitStreamHeap.vc_write_bi_buf_zero
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hk : ∀ m' : Mem,
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend 0#16 biValid
        ("bi_buf" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .eq (.arrow (.var sVar) "bi_buf") (.lit 0 .i32 .none .dec none))) := by
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_buf (by decide) ?_
  rw [vcExprR_lit_mk]
  refine sh.sAt.vc_write_match fd_bi_buf (by decide) (fun _ hp => by cases hp) ?_
  dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast]
  refine ⟨⟨0#16, rfl⟩, fun m' _ hs' hmut' => ?_⟩
  exact hk m' (sh.step_stField fd_bi_buf (by simpa [bv_toInt_zero] using hmut')
    (structAt_bs_set_bi_buf hs') sh.bvLe)

theorem FramePreserved.dropBlks_step {m_clean m m_after : Mem} {S : BlockSet} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hfp : FramePreserved m m_after S) :
    FramePreserved m_clean (dropBlks m_after bs) S := by
  refine ⟨fun b hs hna => ?_, fun b blk hn hs hna => ?_⟩
  · have hnot : b ∉ bs := hslot.not_mem_of_some (Option.isSome_iff_exists.mp hs).choose_spec
    rw [dropBlks_blocks_not_mem m_after bs hnot,
      hfp.1 b (by rwa [hslot.agree b hnot]) hna, hslot.agree b hnot]
  · by_cases hmem : b ∈ bs
    · rw [dropBlks_blocks_mem m_after bs hmem] at hs; cases hs
    · rw [dropBlks_blocks_not_mem m_after bs hmem] at hs
      exact hfp.2 b blk (by rwa [hslot.agree b hmem]) hs hna

theorem StackPostPreserved.dropBlks_step {m_clean m m_after : Mem} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hsp : StackPostPreserved m m_after (fun _ => False)) :
    StackPostPreserved m_clean (dropBlks m_after bs) (fun _ => False) := by
  refine ⟨by rw [dropBlks_nextBlock]; exact Nat.le_trans hslot.next_le hsp.1, fun b blk hb hk => ?_⟩
  have hnot : b ∉ bs := hslot.not_mem_of_some hb
  have hbm : m.blocks b = some blk := (hslot.agree b hnot).trans hb
  obtain ⟨h1, blk', hb', hk'⟩ := hsp.2 b blk hbm hk
  rw [dropBlks_blocks_not_mem m_after bs hnot]
  exact ⟨fun _ => h1 id, blk', hb', hk'⟩

/-- Extract `BiFlushPre` / `BitStreamHeap` setup directly from `DeflateStateInvCore`. -/
theorem deflateCore_bitStream_setup {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {pend bv pbsz : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCore prog.tags gEnv m (.ptr sb soff) dw)
    (hpend : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hbv : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv)
    (hpbsz : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz) :
    ∃ (biBuf : BV16) (pblk : Block),
      dw.stBid ≠ dw.pbufBid ∧
      StructAt prog.tags m dw.stBid 0 internalStateSchema true FieldVals.empty ∧
      Sem.readVal prog.tags m dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr dw.pbufBid 0) ∧
      Sem.readVal prog.tags m dw.stBid 40 (.typedef "ulg" (.int .u64)) =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) ∧
      Sem.readVal prog.tags m dw.stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf) ∧
      Sem.readVal prog.tags m dw.stBid 5940 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv : Int))) ∧
      m.blocks dw.pbufBid = some pblk ∧ pblk.perm = .rw ∧ pbsz ≤ pblk.size ∧
      pend ≤ pbsz ∧ bv ≤ 16 ∧ pbsz < 2 ^ 63 := by
  have hok := internalStateLayoutOK_of_init h
  rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, pOutOff, pending0, _, _, _, _, _,
    biBuf0, biValid0, _, pblk,
    _, hpbs0, hpbufp, _, hp0, _, _, _, _, _, _, hbb0, hbv0, _,
    _, hl32k, hpbs_eq, _, _, hpo_le, hbv_lo, hbv_hi, _, _, _, _,
    hpblk, _, hprw, hpsz, _, _, _⟩
  have hpbs_eq' : pbufSize = pbsz := Option.some.inj (hpbs0.symm.trans hpbsz)
  rcases hpbs_eq'.symm with rfl
  have hpend_eq : pending0 = pend := Option.some.inj (hp0.symm.trans hpend)
  rcases hpend_eq.symm with rfl
  have hstAt := DeflateStateInvCore.to_structAt_empty h hinv
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv
  have hpb_rv : Sem.readVal prog.tags m dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr dw.pbufBid 0) := by
    have := readVal_of_readField?_schema hok rfl fd_pending_buf hpbufp
    simpa [bv_toInt_zero] using this
  have hpend_rv : Sem.readVal prog.tags m dw.stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) := by
    have ⟨_, hrv⟩ := readVal_u64_of_readNatField?_schema hok rfl fd_pending rfl hp0
    simpa [bv_toInt_zero] using hrv
  have ⟨_, hbb_rv⟩ := readVal_u16_of_readNatField?_schema hok rfl fd_bi_buf rfl hbb0
  let biBuf : BV16 := BitVec.ofNat IntKind.u16.bits biBuf0
  have ⟨_, hbv_rv⟩ := readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv
  have hbv_eq_nat : (bv : Int) = biValid0 := by
    unfold readIntField? readField? at hbv0
    have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem fd_bi_valid).1
    dsimp only [internalStateSchema] at hfl
    simp only [hfl, bind, Option.bind] at hbv0
    have hrv' : Sem.readVal prog.tags m dw.stBid (Int64.ofInt ((0 : Int64).toInt + (5940 : Nat))) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv : Int))) := hbv_rv
    rw [hrv'] at hbv0
    have hi := Option.some.inj hbv0
    have hlt31 : bv < 2 ^ 31 := (readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv).1
    simp only [IntKind.bits, BitVec.toInt_ofInt] at hi
    rw [Int.bmod_eq_of_le (by omega) (by omega)] at hi
    exact hi
  exact ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv,
    by simpa [bv_toInt_zero] using hbb_rv, by simpa [bv_toInt_zero] using hbv_rv,
    hpblk, hprw, hpsz, by omega, by omega, by omega⟩

private theorem cty_unqual_idem : ∀ ty : CTy, ty.unqual.unqual = ty.unqual
  | .const_ t => cty_unqual_idem t
  | .typedef _ t => cty_unqual_idem t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

private theorem int64_ofInt_natCast (n : Nat) : Int64.ofInt (n : Int) = Int64.ofNat n := by
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 (n : Int)⟩ = Int64.ofUInt64 ⟨BitVec.ofNat 64 n⟩
  rw [BitVec.ofInt_natCast]

private theorem fieldLayout_ctData_fc_code (tags : TypeEnv) (ht : tags = (progOfTUs Zlib.allFiles).tags)
    {ty : CTy} (hu : ty.unqual = .structTy "ct_data_s") :
    fieldLayout? tags ty "fc" = some (0, ctDataFcUnionTy) ∧
    fieldLayout? tags ctDataFcUnionTy "code" = some (0, .typedef "ush" (.int .u16)) ∧
    fieldLayout? tags ctDataFcUnionTy "freq" = some (0, .typedef "ush" (.int .u16)) := by
  subst ht
  refine ⟨?_, rfl, rfl⟩
  have hfl : fieldLayout? (progOfTUs Zlib.allFiles).tags ty "fc" =
      fieldLayout? (progOfTUs Zlib.allFiles).tags ty.unqual "fc" := by
    unfold fieldLayout?; rw [cty_unqual_idem]
  rw [hfl, hu]; exact fieldLayout_ct_data_s_fc

private theorem fieldLayout_ctData_dl_len (tags : TypeEnv) (ht : tags = (progOfTUs Zlib.allFiles).tags)
    {ty : CTy} (hu : ty.unqual = .structTy "ct_data_s") :
    fieldLayout? tags ty "dl" = some (2, ctDataDlUnionTy) ∧
    fieldLayout? tags ctDataDlUnionTy "len" = some (0, .typedef "ush" (.int .u16)) ∧
    fieldLayout? tags ctDataDlUnionTy "dad" = some (0, .typedef "ush" (.int .u16)) := by
  subst ht
  refine ⟨?_, rfl, rfl⟩
  have hfl : fieldLayout? (progOfTUs Zlib.allFiles).tags ty "dl" =
      fieldLayout? (progOfTUs Zlib.allFiles).tags ty.unqual "dl" := by
    unfold fieldLayout?; rw [cty_unqual_idem]
  rw [hfl, hu]; exact fieldLayout_ct_data_s_dl

/-- Evaluate `baseExpr[idxExpr].fld1.fld2` on a `ct_data` array (`fc.code`, `fc.freq`, `dl.len`, `dl.dad`). -/
theorem vcExprR_ctData_read
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr : CExpr} {fld1 fld2 : String}
    {b : BlockId} {baseOff : Nat} {el : CTy} {blk : Block} {idx : Nat} {foff : Nat} {v : BV16}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hel : el.unqual = .structTy "ct_data_s")
    (hsz_el : sizeofTy prog.tags el = 4)
    (hb : s.mem.blocks b = some blk)
    (hbounds : baseOff + 4 * idx ≤ blk.size)
    (hlim : baseOff + 4 * idx + foff < 2 ^ 63)
    (hfld : (fld1 = "fc" ∧ (fld2 = "code" ∨ fld2 = "freq") ∧ foff = 0) ∨
            (fld1 = "dl" ∧ (fld2 = "len" ∨ fld2 = "dad") ∧ foff = 2))
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx)
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hrd : Sem.readVal prog.tags s.mem b (Int64.ofNat (baseOff + 4 * idx + foff)) (.int .u16) = some (.int .u16 v))
    (hk : K (.int .u16 v) (.int .u16) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.member (.member (.index baseExpr idxExpr) fld1) fld2) K := by
  rw [vcExprR_member_mk, vcExprL_member_mk, vcExprL_index_mk]
  refine vcExprR_mono ?_ hbase
  rintro p pty s1 mv1 mh1 ⟨rfl, hpty, rfl, rfl, rfl⟩
  refine vcExprR_mono ?_ hidx
  rintro iv _ s2 mv2 mh2 ⟨rfl, rfl, rfl, ik, ibv, rfl, hidx_eq⟩
  rw [hpty]
  have hvalAs : Sem.valAsInt? (.int ik ibv) = some (ik, (idx : Int)) := by
    unfold Sem.valAsInt?; dsimp only; rw [hidx_eq]
  rw [hvalAs]
  have hbase_i : (Int64.ofNat baseOff).toInt = (baseOff : Int) := by
    change (BitVec.ofNat 64 baseOff).toInt = (baseOff : Int)
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags s2.mem (.ptr b (Int64.ofNat baseOff)) el (idx : Int) =
      some (.ptr b (Int64.ofNat (baseOff + 4 * idx))) := by
    unfold Sem.evalPtrAdd
    by_cases hz : ((idx : Int) == 0 && cfg.allowAddZeroAny) = true
    · simp only [hz, ↓reduceIte]
      have hi0 : idx = 0 := by simp at hz; omega
      subst hi0; simp
    · have hzf : ((idx : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte, hb, hsz_el, bind, Option.bind, guard, pure, Pure.pure]
      rw [hbase_i, show max (1 : Int) (4 : Nat) = 4 from by decide]
      have h1 : (0 : Int) ≤ (baseOff : Int) + (idx : Int) * 4 := by omega
      have h2 : (baseOff : Int) + (idx : Int) * 4 ≤ (blk.size : Int) := by omega
      simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte]
      congr 2
      rw [show (baseOff : Int) + (idx : Int) * 4 = ((baseOff + 4 * idx : Nat) : Int) by omega]
      exact int64_ofInt_natCast (baseOff + 4 * idx)
  dsimp only
  rw [Sem.evalSubscript_of_containsIndex hbound, hptrAdd]
  have hoff_step : Int64.ofInt ((Int64.ofInt ((Int64.ofNat (baseOff + 4 * idx)).toInt + (foff : Nat))).toInt + (0 : Nat)) =
      Int64.ofNat (baseOff + 4 * idx + foff) := by
    have h1 : (Int64.ofNat (baseOff + 4 * idx)).toInt = (baseOff + 4 * idx : Int) := by
      rw [← int64_ofInt_natCast]; exact int64_ofInt_toInt (by omega) (by omega)
    rw [h1, int64_ofInt_toInt (by omega) (by omega),
      show ((baseOff + 4 * idx : Int) + (foff : Nat)) + (0 : Nat) = ((baseOff + 4 * idx + foff : Nat) : Int) by omega]
    exact int64_ofInt_natCast (baseOff + 4 * idx + foff)
  rcases hfld with ⟨rfl, h2, rfl⟩ | ⟨rfl, h2, rfl⟩
  · obtain ⟨hfc, hcode, hfreq⟩ := fieldLayout_ctData_fc_code prog.tags htags hel
    rw [hfc]; dsimp only
    rcases h2 with rfl | rfl
    · rw [hcode]; dsimp only [vcReadHeapPlace, CTy.decay]
      rw [hoff_step]
      refine ⟨by decide, ⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
      rw [show Sem.readVal prog.tags s2.mem b (Int64.ofNat (baseOff + 4 * idx + 0)) (.typedef "ush" (.int .u16)) =
        some (.int .u16 v) from hrd]
      exact hk
    · rw [hfreq]; dsimp only [vcReadHeapPlace, CTy.decay]
      rw [hoff_step]
      refine ⟨by decide, ⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
      rw [show Sem.readVal prog.tags s2.mem b (Int64.ofNat (baseOff + 4 * idx + 0)) (.typedef "ush" (.int .u16)) =
        some (.int .u16 v) from hrd]
      exact hk
  · obtain ⟨hdl, hlen, hdad⟩ := fieldLayout_ctData_dl_len prog.tags htags hel
    rw [hdl]; dsimp only
    rcases h2 with rfl | rfl
    · rw [hlen]; dsimp only [vcReadHeapPlace, CTy.decay]
      rw [hoff_step]
      refine ⟨by decide, ⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
      rw [show Sem.readVal prog.tags s2.mem b (Int64.ofNat (baseOff + 4 * idx + 2)) (.typedef "ush" (.int .u16)) =
        some (.int .u16 v) from hrd]
      exact hk
    · rw [hdad]; dsimp only [vcReadHeapPlace, CTy.decay]
      rw [hoff_step]
      refine ⟨by decide, ⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
      rw [show Sem.readVal prog.tags s2.mem b (Int64.ofNat (baseOff + 4 * idx + 2)) (.typedef "ush" (.int .u16)) =
        some (.int .u16 v) from hrd]
      exact hk

/-! ### 3.4 `bi_windup` -/

def BiWindupPre (prog : Prog) (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (stBid pbufBid : BlockId) (pbsz pend : Nat) (biBuf : BV16) (biValid : Nat),
    args = [.ptr stBid 0] ∧ stBid ≠ pbufBid ∧
    StructAt prog.tags m stBid 0 internalStateSchema true FieldVals.empty ∧
    Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0) ∧
    Sem.readVal prog.tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) ∧
    Sem.readVal prog.tags m stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf) ∧
    Sem.readVal prog.tags m stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int))) ∧
    (∃ pblk, m.blocks pbufBid = some pblk ∧ pblk.perm = .rw ∧ pbsz ≤ pblk.size) ∧
    pend ≤ pbsz ∧ biValid ≤ 16 ∧ pbsz < 2 ^ 63 ∧
    (8 < biValid → pend + 2 ≤ pbsz) ∧
    (0 < biValid → pend + 1 ≤ pbsz)

def BiWindupPost (prog : Prog) (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧
  ∃ (stBid pbufBid : BlockId) (pbsz pend : Nat) (biBuf : BV16) (biValid : Nat),
    args = [.ptr stBid 0] ∧
    Sem.readVal prog.tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) ∧
    Sem.readVal prog.tags m stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf) ∧
    Sem.readVal prog.tags m stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int))) ∧
    biValid ≤ 16 ∧
    (∃ bu : Int, readIntField? prog.tags m' (.ptr stBid 0) "internal_state" "bi_used" = some bu) ∧
    BitStreamHeap prog.tags m os m' os' stBid pbufBid pbsz pend
      (pend + if 8 < biValid then 2 else if 0 < biValid then 1 else 0)
      0#16 0 ["bi_buf", "bi_valid", "bi_used", "pending"]

private def biWindupAnn : AnnStmt :=
  annotateCStmt {} treesTU_fn_bi_windup.body

private theorem biWindupAnn_erase :
    biWindupAnn.erase = treesTU_fn_bi_windup.body :=
  erase_annotateCStmt {} treesTU_fn_bi_windup.body

private theorem biWindup_biUsed_arith (bv : Nat) (_hbv : bv ≤ 16) :
    let x := (BitVec.ofInt IntKind.i32.bits (bv : Int) - BitVec.ofInt IntKind.i32.bits 1) &&&
      BitVec.ofInt IntKind.i32.bits 7
    0 ≤ x.toInt ∧ x.toInt ≤ 7 := by
  dsimp only
  have h7 : (BitVec.ofInt IntKind.i32.bits 7).toNat = 7 := rfl
  have hlt8 : ((BitVec.ofInt IntKind.i32.bits (bv : Int) - BitVec.ofInt IntKind.i32.bits 1) &&&
      BitVec.ofInt IntKind.i32.bits 7).toNat < 8 := by
    rw [BitVec.toNat_and, h7]
    exact Nat.and_lt_two_pow _ (by decide : 7 < 2 ^ 3)
  have htoInt : ((BitVec.ofInt IntKind.i32.bits (bv : Int) - BitVec.ofInt IntKind.i32.bits 1) &&&
      BitVec.ofInt IntKind.i32.bits 7).toInt =
      (((BitVec.ofInt IntKind.i32.bits (bv : Int) - BitVec.ofInt IntKind.i32.bits 1) &&&
        BitVec.ofInt IntKind.i32.bits 7).toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hbits : (2 ^ IntKind.i32.bits : Nat) = 2 ^ 32 := rfl
    rw [hbits]
    exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))
  rw [htoInt]; omega

theorem biWindup_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_bi_windup biWindupAnn (BiWindupPre prog) (BiWindupPost prog) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hne, hs0, hpb, hpend, hbb, hbv,
    ⟨pblk, hpblk, hprw, hpsz⟩, hple, hbv16, hpbsz_lt, h8, h0⟩
  have sh := BitStreamHeap.init (os := os) hne hs0 hpb hpend hbb hbv ⟨pblk, hpblk, hprw, hpsz⟩ hple hbv16
  have hcomp := internalStateSchemaComplete_of_init h
  dsimp only [treesTU_fn_bi_windup, biWindupAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  have hbv_i : (BitVec.ofInt IntKind.i32.bits (biValid : Int)).toInt = (biValid : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  let r0 : RegEnv := [("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]
  -- Factor the shared 3-statement tail: `bi_used = ...; bi_buf = 0; bi_valid = 0;`
  have htail : ∀ (m1 : Mem) (w1 : List String),
      (∀ w ∈ w1, w = "pending") →
      BitStreamHeap prog.tags m os m1 os stBid pbufBid pbsz pend
        (pend + if 8 < biValid then 2 else if 0 < biValid then 1 else 0) biBuf biValid w1 →
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts gEnv .void
        { normal := fun s' => BiWindupPost prog m os [.ptr stBid 0] .void
            (s'.exitBlock r0.length 0).exitFn (s'.exitBlock r0.length 0).os,
          onBreak := fun _ => False, onContinue := fun _ => False,
          onReturn := fun rv m' os' => BiWindupPost prog m os [.ptr stBid 0] rv m' os' }
        { regs := r0, stack := [], mem := m1, os := os }
        [AnnStmt.expr (.assign .eq (.arrow (.var "s") "bi_used")
           (.binary .add
             (.paren (.binary .bitAnd
               (.paren (.binary .sub (.arrow (.var "s") "bi_valid") (.lit 1 .i32 .none .dec none)))
               (.lit 7 .i32 .none .dec none)))
             (.lit 1 .i32 .none .dec none))),
         AnnStmt.expr (.assign .eq (.arrow (.var "s") "bi_buf") (.lit 0 .i32 .none .dec none)),
         AnnStmt.expr (.assign .eq (.arrow (.var "s") "bi_valid") (.lit 0 .i32 .none .dec none))] := by
    intro m1 w1 hw1 sh1
    rw [vcStmtListGen_cons_mk]
    refine sh1.vc_write_bi_used rfl ?_ (fun m2 bu sh2 hbu2 => ?_)
    · rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk]
      refine vcExprR_arrow_var_structAt rfl (by decide) List.not_mem_nil rfl rfl sh1.sAt
        fd_bi_valid (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
      rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
      dsimp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, valIntNum]
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
      have h1_i : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := rfl
      have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
      have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
      refine ⟨fun _ => ?_, ?_⟩
      · rw [hbv_i, h1_i, hmin32, hmax32]
        rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      · rw [vcExprR_lit_mk]
        dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
        rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
        refine ⟨trivial, ?_⟩
        rw [vcExprR_lit_mk]
        dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
        rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
        simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
        have hsub_eq : BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits (biValid : Int)).toInt =
            BitVec.ofInt IntKind.i32.bits (biValid : Int) := by rw [hbv_i]
        have h1_eq : BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
            BitVec.ofInt IntKind.i32.bits 1 := rfl
        have h7_eq : BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 7).toInt =
            BitVec.ofInt IntKind.i32.bits 7 := rfl
        have ⟨hx0, hx7⟩ := biWindup_biUsed_arith biValid hbv16
        refine ⟨fun _ => ?_, trivial, trivial, _, rfl⟩
        rw [hmin32, hmax32, BitVec.ofInt_toInt, BitVec.ofInt_toInt, hsub_eq, h1_eq, h7_eq,
          show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl,
          decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
    · dsimp only
      -- Start a fresh `BitStreamHeap` at `m2` so `bi_used` stays untouched across `bi_buf = 0; bi_valid = 0;`
      have sh2_fresh : BitStreamHeap prog.tags m2 os m2 os stBid pbufBid pbsz
          (pend + if 8 < biValid then 2 else if 0 < biValid then 1 else 0)
          (pend + if 8 < biValid then 2 else if 0 < biValid then 1 else 0) biBuf biValid [] := by
        rcases sh2.pbufBlk with ⟨pb2, hpb2, hrw2, hsz2, _⟩
        exact BitStreamHeap.init hne (sh2.sAt.congr_vals (fun _ _ _ h => by cases h))
          (by simpa [bv_toInt_zero] using sh2.sAt.readField fd_pending_buf (by vc_field_vals_tac))
          (by simpa [bv_toInt_zero] using sh2.sAt.readField fd_pending (by vc_field_vals_tac))
          (by simpa [bv_toInt_zero] using sh2.sAt.readField fd_bi_buf (by vc_field_vals_tac))
          (by simpa [bv_toInt_zero] using sh2.sAt.readField fd_bi_valid (by vc_field_vals_tac))
          ⟨pb2, hpb2, hrw2, hsz2⟩ sh2.pendLe hbv16
      obtain ⟨sblk2, hsblk2⟩ := sh2.sAt.blk_some
      rw [vcStmtListGen_cons_mk]
      refine sh2_fresh.vc_write_bi_buf_zero rfl (fun m3 sh3 => ?_)
      dsimp only; rw [vcStmtListGen_singleton_mk]
      refine sh3.vc_write_bi_valid rfl (biValid' := 0) (by decide) (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl⟩) (fun m4 sh4 => ?_)
      have hbu4 : readIntField? prog.tags m4 (.ptr stBid 0) "internal_state" "bi_used" = some bu.toInt := by
        unfold readIntField?
        rw [sh4.readField?_unchanged hcomp hsblk2 (by decide)]
        exact hbu2
      have sh_all := (sh2.trans sh4).widen_written (w2 := ["bi_buf", "bi_valid", "bi_used", "pending"]) (fun w hw => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with (rfl | hw1') | (rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [hw1 w hw1']; exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl)
      dsimp only [SymState.exitBlock, SymState.exitFn]
      simp only [List.length_nil, Nat.sub_self, List.drop_zero,
        List.take_zero, List.map_nil, freeStack_nil]
      exact ⟨rfl, rfl, stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hpend, hbb, hbv, hbv16,
        ⟨bu.toInt, hbu4⟩, sh_all⟩
  -- Step `if (s->bi_valid > 8) { put_short(s, s->bi_buf); } else if (s->bi_valid > 0) { put_byte(s, (Byte)s->bi_buf); }`
  rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_var_structAt rfl (by decide) List.not_mem_nil rfl rfl sh.sAt
    fd_bi_valid (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
  dsimp only [valIntNum]
  simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  rw [hbv_i, hbv_i, show (BitVec.ofInt IntKind.i32.bits 8).toInt = 8 from rfl,
    show (BitVec.ofInt IntKind.i32.bits 8).toInt = 8 from rfl]
  dsimp only [vcBranch, vcTruthy]
  by_cases hgt8 : 8 < biValid
  · rw [cmpOrd_gt_true (by omega : (8 : Int) < (biValid : Int)), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
    refine sh.vc_put_short_bi_buf rfl (h8 hgt8) (fun m1 sh1 => ?_)
    dsimp only [SymState.exitBlock]
    simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    refine htail m1 ["pending"] (fun w hw => by simpa using hw) ?_
    simpa only [hgt8, ↓reduceIte] using sh1
  · rw [cmpOrd_gt_false (by omega : ¬ (8 : Int) < (biValid : Int)), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_var_structAt rfl (by decide) List.not_mem_nil rfl rfl sh.sAt
      fd_bi_valid (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
    dsimp only [valIntNum]
    simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rw [hbv_i, hbv_i, show (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 from rfl,
      show (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 from rfl]
    dsimp only [vcBranch, vcTruthy]
    by_cases hgt0 : 0 < biValid
    · rw [cmpOrd_gt_true (by omega : (0 : Int) < (biValid : Int)), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
      refine sh.vc_put_byte rfl (by have := h0 hgt0; omega) (fun m1 _ hs1 => ?_) (fun m1 sh1 => ?_)
      · rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_cast_mk]
        refine vcExprR_arrow_var_structAt rfl (by decide) List.not_mem_nil rfl rfl hs1
          fd_bi_buf (by decide)
          (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; right
            dsimp only; rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
            rw [int64_ofInt_toInt (by omega) (by omega), int64_ofInt_toInt (by omega) (by omega)]; omega)
          (by vc_field_vals_tac) ?_
        dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast]
        exact ⟨rfl, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact sh.hne, .u8, _, rfl⟩
      · dsimp only [SymState.exitBlock]
        simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        refine htail m1 ["pending"] (fun w hw => by simpa using hw) ?_
        simpa only [hgt8, hgt0, ↓reduceIte] using sh1
    · rw [cmpOrd_gt_false (by omega : ¬ (0 : Int) < (biValid : Int)), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      refine htail m [] (fun _ hc => by cases hc) ?_
      simpa only [hgt8, hgt0, ↓reduceIte, Nat.add_zero] using sh

noncomputable def biWindupSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_bi_windup (BiWindupPre prog) (BiWindupPost prog) := by
  refine FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_bi_windup biWindupAnn (BiWindupPre prog) (BiWindupPost prog)
    h.prog_fns_bi_windup biWindupAnn_erase
    (fun p hp => by simp [treesTU_fn_bi_windup] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (biWindup_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hne, hs0, hpb, hpend, hbb, hbv, ⟨pblk, hpblk, _⟩, _⟩
      ⟨_, _, stBid', pbufBid', pbsz', pend', biBuf', biValid', harg, _, _, _, _, _, sh⟩
    injection harg with hptr _; injection hptr with hsb _; rcases hsb with rfl
    have hst_not : stBid ∉ bs := hslot.not_mem_of_some hs0.blk_some.choose_spec
    have hpbuf_not : pbufBid ∉ bs := hslot.not_mem_of_some hpblk
    have hst_eq := hslot.agree stBid hst_not
    have hpb_m := (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb
    have hpb' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_eq : pbufBid' = pbufBid := by
      obtain ⟨s0, hs0b⟩ := hs0.blk_some
      have hs_m : m.blocks stBid = some s0 := hst_eq.trans hs0b
      have hpb_init : Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
          some (.ptr pbufBid' 0) := by
        have := sh.readVal_st_unchanged_range hs_m (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
          (fun i hi => outsideStFields_of_bitStream
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
        rw [← this]; simpa using hpb'
      have heq := hpb_init.symm.trans hpb_m; injection heq with hp; exact (Val.ptr.inj hp).1
    rcases hpb_eq.symm with rfl
    refine ⟨[], fun b => b = stBid ∨ b = pbufBid, fun _ => False, fun _ => False, sh.eff_blocks_both,
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => by rcases h with h1 | h2; exact hst_not (h1 ▸ hx); exact hpbuf_not (h2 ▸ hx)⟩⟩
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨hrv, hos, stBid, pbufBid, pbsz, pend, biBuf, biValid, harg, hpend, hbb, hbv, hbv16, ⟨bu, hbu⟩, sh⟩
    exact ⟨hrv, hos, stBid, pbufBid, pbsz, pend, biBuf, biValid, harg, hpend, hbb, hbv, hbv16,
      ⟨bu, (readIntField?_congr_block prog.tags (hblks stBid)).trans hbu⟩, sh.of_mem_ext hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hne, hs0, hpb, hpend, hbb, hbv,
        ⟨pblk, hpblk, hprw, hpsz⟩, hple, hbv16, hpbsz_lt, h8, h0⟩
    have hst_eq := hslot.agree stBid (hslot.not_mem_of_some hs0.blk_some.choose_spec)
    have hpb_eq := hslot.agree pbufBid (hslot.not_mem_of_some hpblk)
    exact ⟨stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hne, hs0.of_blocks_eq hst_eq,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpend,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hbb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hbv,
      ⟨pblk, hpb_eq.trans hpblk, hprw, hpsz⟩, hple, hbv16, hpbsz_lt, h8, h0⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨stBid, pbufBid, pbsz, pend, biBuf, biValid, rfl, hne, hs0, hpb, hpend, hbb, hbv, ⟨pblk, hpblk, _⟩, _⟩
      ⟨hrv, hos, stBid', pbufBid', pbsz', pend', biBuf', biValid', harg, hpend', hbb', hbv', hbv16', ⟨bu, hbu⟩, sh⟩
    injection harg with hptr _; injection hptr with hsb _; rcases hsb with rfl
    have hst_not : stBid ∉ bs := hslot.not_mem_of_some hs0.blk_some.choose_spec
    have hpbuf_not : pbufBid ∉ bs := hslot.not_mem_of_some hpblk
    have hst_eq := hslot.agree stBid hst_not
    have hst_d := dropBlks_blocks_not_mem m_after bs hst_not
    have hpb_eq : pbufBid' = pbufBid := by
      have hpb_m := (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb
      have hpb' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
      obtain ⟨s0, hs0b⟩ := hs0.blk_some
      have hs_m : m.blocks stBid = some s0 := hst_eq.trans hs0b
      have hpb_init : Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
          some (.ptr pbufBid' 0) := by
        have := sh.readVal_st_unchanged_range hs_m (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
          (fun i hi => outsideStFields_of_bitStream
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
        rw [← this]; simpa using hpb'
      have heq := hpb_init.symm.trans hpb_m; injection heq with hp; exact (Val.ptr.inj hp).1
    rcases hpb_eq.symm with rfl
    exact ⟨hrv, hos, stBid, pbufBid, pbsz', pend', biBuf', biValid', rfl,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hpend',
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hbb',
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hbv',
      hbv16', ⟨bu, (readIntField?_congr_block prog.tags hst_d).trans hbu⟩,
      sh.dropBlks_step hslot hst_not hpbuf_not⟩

/-! ### 3.5 `_tr_stored_block` (`BitStreamHeap`-level spec) -/

theorem staticLtreeVals_256 :
    staticLtreeVals[256]!.1 = 0 ∧ staticLtreeVals[256]!.2 = 7 := by decide

def TrStoredBlockRawPre (prog : Prog) (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (stBid pbufBid : BlockId) (bufPtr : Val) (storedLen : BV64) (last : BV32)
    (pbsz pend : Nat) (biBuf : BV16) (biValid : Nat),
    args = [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] ∧
    (last.toInt = 0 ∨ last.toInt = 1) ∧
    stBid ≠ pbufBid ∧
    StructAt prog.tags m stBid 0 internalStateSchema true FieldVals.empty ∧
    Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0) ∧
    Sem.readVal prog.tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) ∧
    Sem.readVal prog.tags m stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf) ∧
    Sem.readVal prog.tags m stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int))) ∧
    (∃ pblk, m.blocks pbufBid = some pblk ∧ pblk.perm = .rw ∧ pbsz ≤ pblk.size) ∧
    pend + (biValid + 10) / 8 + 4 + storedLen.toNat ≤ pbsz ∧
    biValid ≤ 16 ∧ pbsz < 2 ^ 63 ∧
    (storedLen.toNat = 0 ∨
      (Readable m bufPtr storedLen.toNat ∧
        DisjointFrom bufPtr (fun b => b = stBid ∨ b = pbufBid)))

def TrStoredBlockRawPost (prog : Prog) (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧
  ∃ (stBid pbufBid : BlockId) (bufPtr : Val) (storedLen : BV64) (last : BV32)
    (pbsz pend : Nat) (biBuf : BV16) (biValid : Nat),
    args = [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] ∧
    Sem.readVal prog.tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) ∧
    Sem.readVal prog.tags m stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf) ∧
    Sem.readVal prog.tags m stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int))) ∧
    biValid ≤ 16 ∧
    (∃ bu : Int, readIntField? prog.tags m' (.ptr stBid 0) "internal_state" "bi_used" = some bu) ∧
    BitStreamHeap prog.tags m os m' os' stBid pbufBid pbsz pend
      (pend + (biValid + 10) / 8 + 4 + storedLen.toNat)
      0#16 0 ["bi_buf", "bi_valid", "bi_used", "pending"]

def trStoredBlockAnn : AnnStmt :=
  annotateCStmt {} treesTU_fn__tr_stored_block.body

theorem trStoredBlockAnn_erase :
    trStoredBlockAnn.erase = treesTU_fn__tr_stored_block.body :=
  erase_annotateCStmt {} treesTU_fn__tr_stored_block.body

theorem storedBlock_bits_arith (bv : Nat) (hbv : bv ≤ 16) :
    let bv1 := if 16 - 3 < bv then bv + 3 - 16 else bv + 3
    (if 16 - 3 < bv then 2 else 0) + (if 8 < bv1 then 2 else if 0 < bv1 then 1 else 0) = (bv + 10) / 8 := by
  dsimp only
  by_cases h1 : 16 - 3 < bv
  · simp only [h1, ↓reduceIte]
    have h2 : ¬ (8 < bv + 3 - 16) := by omega
    have h3 : 0 < bv + 3 - 16 := by omega
    simp only [h2, h3, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 8 < bv + 3
    · simp only [h2, ↓reduceIte]; omega
    · have h3 : 0 < bv + 3 := by omega
      simp only [h2, h3, ↓reduceIte]; omega

private theorem coerceCallArgs_memcpy {m : Mem} {bd bs : BlockId} {od os_ : Int64} {n : BV64}
    {t1 t2 t3 : CTy} :
    Sem.coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .int .u64] false
      [(.ptr bd od, t1), (.ptr bs os_, t2), (.int .u64 n, t3)] =
      some [.ptr bd od, .ptr bs os_, .int .u64 n] := by
  unfold Sem.coerceCallArgs
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd,
    beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
    Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast,
    IntKind.signed, bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux]
  have hn : BitVec.ofInt IntKind.u64.bits (n.toNat : Int) = n := by
    rw [BitVec.ofInt_natCast]
    exact BitVec.eq_of_toNat_eq (by
      simp only [IntKind.bits, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by simpa [IntKind.bits] using n.isLt))
  rw [hn]

private theorem structAt_bs_set_pending {tags : TypeEnv} {m : Mem} {stBid pbufBid : BlockId}
    {pend pend' : Nat} {biBuf : BV16} {biValid : Nat}
    (hs : StructAt tags m stBid 0 internalStateSchema true
      (((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend')))) :
    StructAt tags m stBid 0 internalStateSchema true
      ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend'))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))) :=
  hs.congr_vals (fun f v _ hv => by
    dsimp only [FieldVals.set] at hv ⊢
    by_cases h1 : f.name = "bi_valid"
    · simp only [beq_iff_eq, h1, ↓reduceIte] at hv ⊢; exact hv
    · by_cases h2 : f.name = "bi_buf"
      · simp only [beq_iff_eq, h2, ↓reduceIte] at hv ⊢; exact hv
      · by_cases h3 : f.name = "pending"
        · simp only [beq_iff_eq, h3, ↓reduceIte] at hv ⊢; exact hv
        · simp only [beq_iff_eq, h1, h2, h3, ↓reduceIte] at hv ⊢; exact hv)

/-- Step `s->pending += stored_len` after copying `storedLen` initialized bytes into `pbufBid[pend..pend+storedLen)`
(or a no-op when `storedLen = 0`). -/
private theorem bitStream_vc_addEq_pending_copy
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState}
    {mInit mPre mCur : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar lenVar : String} {storedLen : BV64}
    (sh : BitStreamHeap prog.tags mInit osInit mPre s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hlenVar : s.regs.lookup lenVar = some (.int .u64 storedLen, .typedef "ulg" (.int .u64)))
    (hmem : s.mem = mCur)
    (hfit : pend + storedLen.toNat ≤ pbsz)
    (heff_copy : LocalEffect mPre mCur s.os s.os
      (if storedLen.toNat = 0 then [] else [(pbufBid, pend, pend + storedLen.toNat)])
      (fun _ => False) (fun _ => False) (fun _ => False))
    (hpbuf_copy : ∃ pb, mCur.blocks pbufBid = some pb ∧ pb.perm = .rw ∧ pbsz ≤ pb.size ∧
      (∀ i, pend ≤ i → i < pend + storedLen.toNat → ∃ u : UInt8, pb.bytes i = .byte u))
    (hk : ∀ m',
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 (pend + storedLen.toNat)
        biBuf biValid ("pending" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .addEq (.arrow (.var sVar) "pending") (.var lenVar))) := by
  subst hmem
  obtain ⟨sblkPre, hsblkPre⟩ := sh.sAt.blk_some
  have hst_eq : s.mem.blocks stBid = mPre.blocks stBid := by
    refine heff_copy.2.2.1 stBid (by simp [hsblkPre]) ?_ id id
    by_cases hz : storedLen.toNat = 0
    · simp only [hz, ↓reduceIte]; exact touchesBlock_nil stBid
    · simp only [hz, ↓reduceIte]; rintro ⟨r, hr, hrb⟩
      simp only [List.mem_singleton] at hr; subst hr; exact sh.hne hrb.symm
  have hsAtCur := sh.sAt.of_blocks_eq hst_eq
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl hsAtCur
    fd_pending (by decide) ?_
  rw [vcExprR_var_mk, hlenVar, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine hsAtCur.vc_compound_write_match rfl fd_pending (by decide) (by vc_field_vals_tac)
    (fun _ hp => by cases hp) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.isPtr, CTy.intKind?, CTy.decay, CTy.unqual]
  rw [show IntKind.usualArith .u64 .u64 = .u64 from rfl]
  dsimp only [valIntNum]
  simp only [show IntKind.u64.signed = false from rfl]
  refine ⟨(fun hc => by cases hc), ?_⟩
  have hlt_p : pend < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
  have hlt_n : storedLen.toNat < 2 ^ 64 := by simpa [IntKind.bits] using storedLen.isLt
  have hlt_sum : pend + storedLen.toNat < 2 ^ 64 := by have := sh.pbszLt; omega
  have hsum_bv : Sem.ofIntCast .u64
      (valIntNum .u64
        (BitVec.ofInt IntKind.u64.bits (if false = true then (BitVec.ofNat IntKind.u64.bits pend).toInt else (BitVec.ofNat IntKind.u64.bits pend).toNat) +
         BitVec.ofInt IntKind.u64.bits (if false = true then storedLen.toInt else storedLen.toNat))) =
      .int .u64 (BitVec.ofNat IntKind.u64.bits (pend + storedLen.toNat)) := by
    dsimp only [Sem.ofIntCast, valIntNum]
    simp only [show IntKind.u64.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (Val.int .u64)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
      BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (((pend % 2 ^ 64) % 2 ^ 64 + storedLen.toNat % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 = (pend + storedLen.toNat) % 2 ^ 64
    rw [Nat.mod_eq_of_lt hlt_p, Nat.mod_eq_of_lt hlt_p, Nat.mod_eq_of_lt hlt_n,
      Nat.mod_eq_of_lt hlt_sum, Nat.mod_eq_of_lt hlt_sum]
  refine ⟨⟨BitVec.ofNat IntKind.u64.bits (pend + storedLen.toNat), by
      dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, valIntNum]
      exact hsum_bv⟩, fun m' _ hs' hmut' => ?_⟩
  rw [hsum_bv] at hs'
  have hmut_st : MemMutRange s.mem m' stBid 40 48 := by simpa [bv_toInt_zero] using hmut'
  have hpb_eq' : m'.blocks pbufBid = s.mem.blocks pbufBid := hmut_st.2.1 pbufBid sh.hne.symm
  have heff_all : LocalEffect mInit m' osInit s.os
      (if pend0 = pend + storedLen.toNat then [(stBid, 0, 5968)]
       else [(stBid, 0, 5968), (pbufBid, pend0, pend + storedLen.toNat)])
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    have h12_0 := sh.eff.trans heff_copy
    have hf_eq : (fun b => False ∨ False ∧ (mInit.blocks b).isSome = true) = (fun _ => False) :=
      funext fun _ => propext ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> exact h, False.elim⟩
    have h12 := hf_eq ▸ h12_0
    have h12_norm : LocalEffect mInit s.mem osInit s.os
        (if pend0 = pend + storedLen.toNat then [(stBid, 0, 5968)]
         else [(stBid, 0, 5968), (pbufBid, pend0, pend + storedLen.toNat)])
        (fun _ => False) (fun _ => False) (fun _ => False) := by
      have hp0 := sh.pendMono
      by_cases h0s : pend0 = pend + storedLen.toNat
      · have h0p : pend0 = pend := by omega
        have hz : storedLen.toNat = 0 := by omega
        simp only [h0p, hz, ↓reduceIte, List.append_nil] at h12
        simp only [h0s, ↓reduceIte]
        exact h12.mono (fun _ _ h => h) (fun _ h => h)
          (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact False.elim h)
          (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact False.elim h)
      · simp only [h0s, ↓reduceIte]
        refine h12.mono ?_ ?_
          (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact False.elim h)
          (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact False.elim h)
        · intro x i ⟨r, hr, hrb, ha, hb⟩
          rcases List.mem_append.mp hr with hr1 | hr2
          · by_cases h0p : pend0 = pend
            · simp only [h0p, ↓reduceIte, List.mem_singleton] at hr1; subst hr1
              exact ⟨(stBid, 0, 5968), .head _, hrb, ha, hb⟩
            · simp only [h0p, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr1
              rcases hr1 with rfl | rfl
              · exact ⟨(stBid, 0, 5968), .head _, hrb, ha, hb⟩
              · exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb, ha, by dsimp only at hb ⊢; omega⟩
          · by_cases hz : storedLen.toNat = 0
            · simp only [hz, ↓reduceIte, List.not_mem_nil] at hr2
            · simp only [hz, ↓reduceIte, List.mem_singleton] at hr2; subst hr2
              exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb, by dsimp only at ha ⊢; omega, hb⟩
        · intro x ⟨r, hr, hrb⟩
          rcases List.mem_append.mp hr with hr1 | hr2
          · by_cases h0p : pend0 = pend
            · simp only [h0p, ↓reduceIte, List.mem_singleton] at hr1; subst hr1
              exact ⟨(stBid, 0, 5968), .head _, hrb⟩
            · simp only [h0p, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr1
              rcases hr1 with rfl | rfl
              · exact ⟨(stBid, 0, 5968), .head _, hrb⟩
              · exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb⟩
          · by_cases hz : storedLen.toNat = 0
            · simp only [hz, ↓reduceIte, List.not_mem_nil] at hr2
            · simp only [hz, ↓reduceIte, List.mem_singleton] at hr2; subst hr2
              exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb⟩
    by_cases h0s : pend0 = pend + storedLen.toNat
    · simp only [h0s, ↓reduceIte] at h12_norm ⊢
      exact h12_norm.step_memMutRange_gen hmut_st (by rw [hst_eq, hsblkPre]; rfl)
        (Or.inr ⟨⟨(stBid, 0, 5968), .head _, rfl⟩,
          fun i h1 h2 => ⟨(stBid, 0, 5968), .head _, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
    · simp only [h0s, ↓reduceIte] at h12_norm ⊢
      exact h12_norm.step_memMutRange_gen hmut_st (by rw [hst_eq, hsblkPre]; rfl)
        (Or.inr ⟨⟨(stBid, 0, 5968), .head _, rfl⟩,
          fun i h1 h2 => ⟨(stBid, 0, 5968), .head _, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
  refine hk m' ⟨sh.hne, heff_all, structAt_bs_set_pending hs', ?_, ?_,
    by have := sh.pendMono; omega, hfit, sh.pbszLt, sh.bvLe⟩
  · intro s0 s1 h0 h1 off hout
    obtain ⟨sblk1, hs1b, _, hbytes1⟩ := hmut_st.2.2 sblkPre (hst_eq.trans hsblkPre)
    rw [hs1b] at h1; cases h1
    have hfd_mem : (⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩ : FieldDesc) ∈ internalStateSchema.fields :=
      (StructSchema.field?_mem (by trees_schema_field_tac : internalStateSchema.field? "pending" = some _)).1
    have hnot_p : ¬ (40 ≤ off ∧ off < 48) := hout _ hfd_mem (.head _)
    rw [hbytes1 off (by omega)]
    exact sh.stBytes s0 sblkPre h0 hsblkPre off (fun f hf hfw => hout f hf (.tail _ hfw))
  · rcases sh.pbufBlk with ⟨pbPre, hpbPre, _, _, hconPre⟩
    rcases hpbuf_copy with ⟨pbCur, hpbCur, hrwCur, hszCur, hconCur⟩
    refine ⟨pbCur, hpb_eq'.trans hpbCur, hrwCur, hszCur, fun i hi1 hi2 => ?_⟩
    by_cases hilt : i < pend
    · by_cases hz : storedLen.toNat = 0
      · simp only [hz, ↓reduceIte] at heff_copy
        have hpeq := heff_copy.2.2.1 pbufBid (by simp [hpbPre]) (touchesBlock_nil pbufBid) id id
        rw [hpbCur, hpbPre, Option.some.injEq] at hpeq; subst hpeq
        exact hconPre i hi1 hilt
      · simp only [hz, ↓reduceIte] at heff_copy
        obtain ⟨pb', hpb', _, hout⟩ := heff_copy.2.2.2.1 pbufBid pbPre hpbPre (Or.inl ⟨(pbufBid, pend, pend + storedLen.toNat), .head _, rfl⟩) id
        rw [hpbCur, Option.some.injEq] at hpb'; subst pb'
        have hnot : ¬ InMutRanges [(pbufBid, pend, pend + storedLen.toNat)] pbufBid i := by
          rintro ⟨r, hr, _, ha, _⟩; simp only [List.mem_singleton] at hr; subst hr; dsimp only at ha; omega
        rw [hout id i hnot]; exact hconPre i hi1 hilt
    · exact hconCur i (by omega) hi2

theorem trStoredBlockRaw_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    let fbw := biWindupSpec h userExt
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (treesBaseSpecs h userExt) fbw.spec)
      treesTU_fn__tr_stored_block trStoredBlockAnn
      (TrStoredBlockRawPre prog) (TrStoredBlockRawPost prog) := by
  intro fbw
  have hctr_bw : (Zlib.Proof.SpecEnv.insert (treesBaseSpecs h userExt) fbw.spec).toContracts
      "bi_windup" = some fbw.spec.toCallContract := by
    rw [SpecEnv.toContracts_apply, ← show fbw.spec.sym = "bi_windup" from fbw.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_mc : (Zlib.Proof.SpecEnv.insert (treesBaseSpecs h userExt) fbw.spec).toContracts
      "memcpy" = some (@memcpySpec prog zlibPointerConfig (zlibExt userExt)
        h.prog_fns_memcpy (zlibExt_memcpy_iff_tr userExt)).toCallContract := by
    rw [SpecEnv.toContracts_apply]
    dsimp only [Zlib.Proof.SpecEnv.insert, insertSpec]
    rw [ite_eq_right (fun hc => by rw [fbw.sym_eq] at hc; cases hc)]
    unfold treesBaseSpecs
    have hmc_sym : (@memcpySpec prog zlibPointerConfig (zlibExt userExt)
        h.prog_fns_memcpy (zlibExt_memcpy_iff_tr userExt)).sym = "memcpy" := rfl
    rw [← hmc_sym, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨stBid, pbufBid, bufPtr, storedLen, last, pbsz, pend, biBuf, bv,
    rfl, hlast, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, ⟨pblk, hpblk, hprw, hpsz⟩,
    hroom, hbv16, hpbsz_lt, hbuf⟩
  have sh0 := BitStreamHeap.init (os := os) hne hstAt hpb_rv hpend_rv hbb_rv hbv_rv
    ⟨pblk, hpblk, hprw, hpsz⟩ (by omega) hbv16
  dsimp only [treesTU_fn__tr_stored_block, trStoredBlockAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  -- 1. `send_bits(s, (STORED_BLOCK << 1) + last, 3)`
  refine sh0.vc_send_bits (sVar := "s") rfl (by decide) (by decide) rfl rfl (lenVal := 3) (by decide) (by decide)
    (fun h1 => by
      have hba := storedBlock_bits_arith bv hbv16; dsimp only at hba
      simp only [h1, ↓reduceIte] at hba; omega)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, .i32, _, rfl, rfl⟩)
    (by
      rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
      rw [show IntKind.i32.promote = .i32 from rfl]
      dsimp only [valIntNum]
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
      refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
      rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
      rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
      have h0i : (BitVec.ofInt IntKind.i32.bits
          (BitVec.ofInt IntKind.i32.bits
            ((BitVec.ofInt IntKind.i32.bits 0).toInt * 2 ^ (BitVec.ofInt IntKind.i32.bits 1).toInt.toNat)).toInt).toInt = 0 := by decide
      have hli : (BitVec.ofInt IntKind.i32.bits last.toInt).toInt = last.toInt := by
        rw [BitVec.ofInt_toInt]
      refine ⟨fun _ => ?_, trivial, trivial, trivial, .i32, _, rfl, ?_⟩
      · unfold IntKind.inRange
        rw [show IntKind.i32.minVal = -2147483648 from by decide,
          show IntKind.i32.maxVal = 2147483647 from by decide,
          h0i, hli, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      · change (BitVec.ofInt IntKind.u16.bits _).toNat < 2 ^ 15
        simp only [IntKind.signed, ↓reduceIte]
        have h0_bv : BitVec.ofInt IntKind.i32.bits
            (BitVec.ofInt IntKind.i32.bits ((BitVec.ofInt IntKind.i32.bits 0).toInt * 2 ^ (BitVec.ofInt IntKind.i32.bits 1).toInt.toNat)).toInt =
            (0 : BitVec IntKind.i32.bits) := by decide
        rw [h0_bv, show (0 : BitVec IntKind.i32.bits) + BitVec.ofInt IntKind.i32.bits last.toInt =
          BitVec.ofInt IntKind.i32.bits last.toInt from BitVec.zero_add _, BitVec.ofInt_toInt]
        rcases hlast with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide)
    (fun m1 biBuf1 sh1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  let pend1 := if 16 - 3 < bv then pend + 2 else pend
  let bv1 := if 16 - 3 < bv then bv + 3 - 16 else bv + 3
  have hbv1_le : bv1 ≤ 16 := by
    dsimp only [bv1]; by_cases h1 : 16 - 3 < bv <;> simp only [h1, ↓reduceIte] <;> omega
  have hbits_eq := storedBlock_bits_arith bv hbv16
  dsimp only at hbits_eq
  have hpend1_eq : pend1 = pend + if 16 - 3 < bv then 2 else 0 := by
    dsimp only [pend1]; by_cases h1 : 16 - 3 < bv <;> simp only [h1, ↓reduceIte] <;> omega
  -- 2. `bi_windup(s)`
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_bi_windup ?_
  dsimp only [CTy.unqual]; rw [hctr_bw]; dsimp only [CallSpec.toCallContract]
  refine ⟨fbw.sym_eq.symm, fbw.retTy_eq.symm, by rw [fbw.paramTys_eq], fbw.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco_bw : Sem.coerceCallArgs m1 fbw.spec.paramTys fbw.spec.variadic
      [(.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr stBid 0] := by
    rw [fbw.paramTys_eq, fbw.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨stBid, 0, rfl⟩)
  rw [hco_bw]; dsimp only; rw [fbw.pre_eq]
  rcases sh1.pbufBlk with ⟨pblk1, hpblk1, hprw1, hpsz1, _⟩
  have hpb1_rv := by simpa [bv_toInt_zero] using sh1.sAt.readField fd_pending_buf (by vc_field_vals_tac)
  have hpend1_rv := by simpa [bv_toInt_zero] using sh1.sAt.readField fd_pending (by vc_field_vals_tac)
  have hbb1_rv := by simpa [bv_toInt_zero] using sh1.sAt.readField fd_bi_buf (by vc_field_vals_tac)
  have hbv1_rv := by simpa [bv_toInt_zero] using sh1.sAt.readField fd_bi_valid (by vc_field_vals_tac)
  refine ⟨⟨stBid, pbufBid, pbsz, pend1, biBuf1, bv1, rfl, hne,
      sh1.sAt.congr_vals (fun _ _ _ h => by cases h),
      hpb1_rv, hpend1_rv, hbb1_rv, hbv1_rv, ⟨pblk1, hpblk1, hprw1, hpsz1⟩,
      by omega, hbv1_le, hpbsz_lt,
      fun hgt8 => by
        dsimp only [pend1, bv1] at hgt8 ⊢
        simp only [hgt8, ↓reduceIte] at hbits_eq; omega,
      fun hgt0 => by
        dsimp only [pend1, bv1] at hgt0 ⊢
        by_cases hgt8 : 8 < (if 16 - 3 < bv then bv + 3 - 16 else bv + 3)
        · simp only [hgt8, ↓reduceIte] at hbits_eq; omega
        · simp only [hgt8, hgt0, ↓reduceIte] at hbits_eq; omega⟩, ?_⟩
  intro rv m2 os2 hpost_bw
  rw [fbw.post_eq] at hpost_bw
  rcases hpost_bw with ⟨rfl, hos2, stBid', pbufBid', pbsz', pend1', biBuf1', bv1', harg,
    hpend1_rv', hbb1_rv', hbv1_rv', _, ⟨bu2, hbu2⟩, sh_bw⟩
  rcases hos2.symm with rfl
  injection harg with hp; injection hp with hsb_eq _; rcases hsb_eq with rfl
  have hpend1_eq' : pend1' = pend1 := by
    have heq := hpend1_rv'.symm.trans hpend1_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toNat hbv_eq
    have hlt1 : pend1' < 2 ^ 64 := by have := sh_bw.pendLe; have := sh_bw.pbszLt; omega
    have hlt2 : pend1 < 2 ^ 64 := by omega
    simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at h1
    change pend1' = pend1 % 2 ^ 64 at h1
    rw [Nat.mod_eq_of_lt hlt2] at h1
    exact h1
  rcases hpend1_eq'.symm with rfl
  have hbv1_eq : bv1' = bv1 := by
    have heq := hbv1_rv'.symm.trans hbv1_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toInt hbv_eq
    simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1
    omega
  rcases hbv1_eq.symm with rfl
  have hpbuf_eq : pbufBid' = pbufBid := by
    obtain ⟨s1b, hs1b⟩ := sh1.sAt.blk_some
    have hpb2' := sh_bw.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_init : Sem.readVal prog.tags m1 stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr pbufBid' 0) := by
      have := sh_bw.readVal_st_unchanged_range hs1b (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
        (fun i hi => outsideStFields_of_bitStream
          (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
      rw [← this]; simpa using hpb2'
    have heq := hpb_init.symm.trans hpb1_rv; injection heq with hptr; exact (Val.ptr.inj hptr).1
  rcases hpbuf_eq.symm with rfl
  let pend2 := pend + (bv + 10) / 8
  have hpend2_eq : pend1 + (if 8 < bv1 then 2 else if 0 < bv1 then 1 else 0) = pend2 := by
    dsimp only [pend1, pend2, bv1]; omega
  have hsh_bw' : BitStreamHeap prog.tags m1 os m2 os stBid pbufBid pbsz pend1 pend2 0#16 0
      ["bi_buf", "bi_valid", "bi_used", "pending"] := by
    rw [← hpend2_eq]
    exact sh_bw.with_pbsz hpblk1 (by omega) hpsz1 hpbsz_lt
  have sh02 := sh1.trans hsh_bw'
  rcases sh02.pbufBlk with ⟨pblk2, hpblk2, hprw2, hpsz2, _⟩
  obtain ⟨sblk2, hsblk2⟩ := sh02.sAt.blk_some
  have sh2_fresh : BitStreamHeap prog.tags m2 os m2 os stBid pbufBid pbsz pend2 pend2 0#16 0 [] :=
    BitStreamHeap.init hne (sh02.sAt.congr_vals (fun _ _ _ h => by cases h))
      (by simpa [bv_toInt_zero] using sh02.sAt.readField fd_pending_buf (by vc_field_vals_tac))
      (by simpa [bv_toInt_zero] using sh02.sAt.readField fd_pending (by vc_field_vals_tac))
      (by simpa [bv_toInt_zero] using sh02.sAt.readField fd_bi_buf (by vc_field_vals_tac))
      (by simpa [bv_toInt_zero] using sh02.sAt.readField fd_bi_valid (by vc_field_vals_tac))
      ⟨pblk2, hpblk2, hprw2, hpsz2⟩ (by omega) (by decide)
  -- 3. `put_short(s, (ush)stored_len)`
  rw [vcStmtListGen_cons_mk]
  refine sh2_fresh.vc_put_short rfl (by omega) (fun pCur mCur hsCur => by
      rw [vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_var_mk]
      simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      dsimp only [vcCast, vcPureCast?, valIntNum, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast]
      exact ⟨rfl, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne, .u16, _, rfl, rfl⟩)
    (fun m3 sh23 => ?_)
  -- 4. `put_short(s, (ush)~stored_len)`
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine sh23.vc_put_short rfl (by omega) (fun pCur mCur hsCur => by
      rw [vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_unary_mk, vcExprR_var_mk]
      simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      unfold vcUnary vcIntUnOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, valIntNum]
      rw [show IntKind.u64.promote = .u64 from rfl]
      refine ⟨trivial, ?_⟩
      dsimp only [vcCast, vcPureCast?, valIntNum, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast]
      exact ⟨rfl, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne, .u16, _, rfl, rfl⟩)
    (fun m4 sh24 => ?_)
  have hcomp := internalStateSchemaComplete_of_init h
  let r0_sb : RegEnv :=
    [("last", .int .i32 last, .int .i32),
     ("stored_len", .int .u64 storedLen, .typedef "ulg" (.int .u64)),
     ("buf", bufPtr, .ptr (.typedef "charf" (.int .i8))),
     ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]
  have htail_add : ∀ (m5 : Mem),
      LocalEffect m4 m5 os os
        (if storedLen.toNat = 0 then [] else [(pbufBid, pend2 + 2 + 2, pend2 + 2 + 2 + storedLen.toNat)])
        (fun _ => False) (fun _ => False) (fun _ => False) →
      (∃ pb, m5.blocks pbufBid = some pb ∧ pb.perm = .rw ∧ pbsz ≤ pb.size ∧
        (∀ i, pend2 + 2 + 2 ≤ i → i < pend2 + 2 + 2 + storedLen.toNat → ∃ u : UInt8, pb.bytes i = .byte u)) →
      vcStmtListGen true prog zlibPointerConfig
        (Zlib.Proof.SpecEnv.insert (treesBaseSpecs h userExt) fbw.spec).toContracts gEnv .void
        { normal := fun s' => TrStoredBlockRawPost prog m os
            [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] .void
            (s'.exitBlock r0_sb.length 0).exitFn (s'.exitBlock r0_sb.length 0).os,
          onBreak := fun _ => False, onContinue := fun _ => False,
          onReturn := fun rv m' os' => TrStoredBlockRawPost prog m os
            [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] rv m' os' }
        { regs := r0_sb, stack := [], mem := m5, os := os }
        [AnnStmt.expr (.assign .addEq (.arrow (.var "s") "pending") (.var "stored_len"))] := by
    intro m5 heff_c hpbuf_c
    rw [vcStmtListGen_singleton_mk]
    refine bitStream_vc_addEq_pending_copy sh24 rfl rfl rfl (by omega) heff_c hpbuf_c (fun m6 sh26 => ?_)
    have hbu6 : readIntField? prog.tags m6 (.ptr stBid 0) "internal_state" "bi_used" = some bu2 := by
      unfold readIntField?
      rw [sh26.readField?_unchanged hcomp hsblk2 (by decide)]
      exact hbu2
    have sh_all := (sh02.trans sh26).widen_written (w2 := ["bi_buf", "bi_valid", "bi_used", "pending"]) (fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with ((rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl) <;> simp)
    have htot_eq : pend2 + 2 + 2 + storedLen.toNat = pend + (bv + 10) / 8 + 4 + storedLen.toNat := rfl
    rw [htot_eq] at sh_all
    dsimp only [SymState.exitBlock, SymState.exitFn]
    simp only [List.length_nil, Nat.sub_self, List.drop_zero,
      List.take_zero, List.map_nil, freeStack_nil]
    exact ⟨rfl, rfl, stBid, pbufBid, bufPtr, storedLen, last, pbsz, pend, biBuf, bv,
      rfl, hpend_rv, hbb_rv, hbv_rv, hbv16, ⟨bu2, hbu6⟩, sh_all⟩
  -- 5. `if (stored_len) memcpy(s->pending_buf + s->pending, (Bytef *)buf, stored_len);`
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [vcBranch, vcTruthy]
  refine ⟨fun hne0 => ?_, fun heq0 => ?_⟩
  · have hnz : storedLen.toNat ≠ 0 := fun hz => hne0 (BitVec.eq_of_toNat_eq hz)
    rcases hbuf with hz0 | ⟨⟨bb, bo, bblk, hbuf_eq, hbb_m, hin_b, hbytes_b⟩, hdisj_b⟩
    · exact False.elim (hnz hz0)
    subst hbuf_eq
    have hbb_ne : bb ≠ stBid ∧ bb ≠ pbufBid := by
      unfold DisjointFrom at hdisj_b
      exact ⟨fun h => hdisj_b bb (by simp [PtrBlock]) (Or.inl h),
             fun h => hdisj_b bb (by simp [PtrBlock]) (Or.inr h)⟩
    have sh04 := sh02.trans sh24
    have hbb_m4 : m4.blocks bb = some bblk :=
      (sh04.eff_blocks_both.2.2.1 bb (by simp [hbb_m]) (touchesBlock_nil bb)
        (fun h => by rcases h with h1 | h2; exact hbb_ne.1 h1; exact hbb_ne.2 h2) id).trans hbb_m
    let bytes := (List.range storedLen.toNat).map fun i => bblk.bytes (bo.toInt.toNat + i)
    have hrb4 : m4.readBytes bb bo storedLen.toNat = some bytes :=
      readBytes_of_bounds hbb_m4 hin_b
    rcases sh24.pbufBlk with ⟨pblk4, hpblk4, hprw4, hpsz4, _⟩
    rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memcpy ?_
    dsimp only [CTy.unqual]; rw [hctr_mc]; dsimp only [CallSpec.toCallContract, memcpySpec, CallSpec.of_ext]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_var_structAt rfl (by decide) List.not_mem_nil rfl rfl sh24.sAt
      fd_pending_buf (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcExprR_arrow_var_structAt rfl (by decide) List.not_mem_nil rfl rfl sh24.sAt
      fd_pending (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    unfold vcBinary
    rw [show (((CTy.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))).decay.isPtr ||
        (CTy.typedef "ulg" (.int .u64)).decay.isPtr ||
        isFnCTy (CTy.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))).decay ||
        isFnCTy (CTy.typedef "ulg" (.int .u64)).decay) &&
        (BinOp.add == BinOp.eq || BinOp.add == BinOp.ne)) = false from by decide]
    dsimp only [↓reduceIte, Sem.applyBinary, CTy.decay, CTy.isPtr, CTy.unqual, Sem.valAsInt?]
    simp only [show IntKind.u64.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have hlt4 : pend2 + 2 + 2 < 2 ^ 64 := by omega
    have hsz_u8 : sizeofTy prog.tags (.typedef "Bytef" (.typedef "Byte" (.int .u8))) = 1 := by
      rw [← C99.Proof.sizeofTy_unqual]; exact sizeofTy_int _ .u8
    have hptrAdd : Sem.evalPtrAdd zlibPointerConfig prog.tags m4 (.ptr pbufBid 0)
        (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
        ((BitVec.ofNat IntKind.u64.bits (pend2 + 2 + 2)).toNat : Int) =
        some (.ptr pbufBid (Int64.ofNat (pend2 + 2 + 2))) := by
      unfold Sem.evalPtrAdd
      have htn : (BitVec.ofNat IntKind.u64.bits (pend2 + 2 + 2)).toNat = pend2 + 2 + 2 := by
        simp only [IntKind.bits, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt4
      rw [htn]
      have hne0_p : ((((pend2 + 2 + 2 : Nat) : Int) == 0) && zlibPointerConfig.allowAddZeroAny) = false := by
        have : (((pend2 + 2 + 2 : Nat) : Int) == 0) = false := by simp; omega
        rw [this]; rfl
      simp only [hne0_p, Bool.false_eq_true, ↓reduceIte, hpblk4, hsz_u8, bind, Option.bind, guard, pure, Pure.pure]
      rw [show (0 : Int64).toInt = 0 from rfl, show max (1 : Int) (1 : Nat) = 1 from by decide]
      have h1 : (0 : Int) ≤ 0 + ((pend2 + 2 + 2 : Nat) : Int) * 1 := by omega
      have h2 : 0 + ((pend2 + 2 + 2 : Nat) : Int) * 1 ≤ (pblk4.size : Int) := by omega
      simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte]
      congr 2
      rw [show (0 : Int) + ((pend2 + 2 + 2 : Nat) : Int) * 1 = ((pend2 + 2 + 2 : Nat) : Int) by omega]
      exact int64_ofInt_natCast (pend2 + 2 + 2)
    rw [hptrAdd]; simp only [Option.map, Bool.true_or, ↓reduceIte]
    rw [vcCallArgs_cons_mk, vcExprR_cast_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    simp only [vcCast, vcPureCast?, CTy.isVoid, CTy.unqual, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append, CTy.decay]
    rw [coerceCallArgs_memcpy]; dsimp only
    have hoff4 : (Int64.ofNat (pend2 + 2 + 2)).toInt = ((pend2 + 2 + 2 : Nat) : Int) := by
      change (BitVec.ofNat 64 (pend2 + 2 + 2)).toInt = ((pend2 + 2 + 2 : Nat) : Int)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt4,
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hdisj_mc : Libc.ptrDisjointOrEq pbufBid (Int64.ofNat (pend2 + 2 + 2)) bb bo storedLen.toNat = true := by
      unfold Libc.ptrDisjointOrEq
      have hne_b : (pbufBid != bb) = true := bne_iff_ne.mpr hbb_ne.2.symm
      simp [hne_b]
    have hwr_mc : Libc.validWritableRange m4 pbufBid (Int64.ofNat (pend2 + 2 + 2)) storedLen.toNat = true := by
      rw [validWritableRange_iff]
      refine ⟨pblk4, hpblk4, hprw4, ?_⟩
      unfold Mem.inBounds; rw [hoff4]; simp only [decide_eq_true_iff, Bool.and_eq_true]; dsimp only [pend2]; omega
    refine ⟨⟨pbufBid, bb, Int64.ofNat (pend2 + 2 + 2), bo, storedLen, bytes, rfl, hdisj_mc, hrb4, hwr_mc⟩, ?_⟩
    intro rv m5 os5 hpost_mc
    rcases hpost_mc with ⟨bd', bs', od', os_', n', hargs_mc, _, hos5_eq, hle_mc, hother_mc, hwr_mc'⟩
    rcases hos5_eq.symm with rfl
    injection hargs_mc with h0 h12; injection h0 with hbd_eq hod_eq
    injection h12 with h1 h23; injection h1 with hbs_eq hos_eq
    injection h23 with h2; injection h2 with _ hn_eq
    subst hbd_eq hod_eq hbs_eq hos_eq hn_eq
    obtain ⟨pblk5, hpblk5, hwa5⟩ := hwr_mc' pblk4 bytes hpblk4 hrb4
    have hlen_bytes : bytes.length = storedLen.toNat := by simp [bytes]
    have hmut_mc : MemMutRange m4 m5 pbufBid (pend2 + 2 + 2) (pend2 + 2 + 2 + storedLen.toNat) := by
      refine ⟨hle_mc, hother_mc, fun blk0 hb0 => ?_⟩
      rw [hpblk4, Option.some.injEq] at hb0; subst blk0
      refine ⟨pblk5, hpblk5, hwa5.1, fun i hout => ?_⟩
      have hbw := hwa5.2 i
      have hnot : ¬ ((Int64.ofNat (pend2 + 2 + 2)).toInt.toNat ≤ i ∧
          i < (Int64.ofNat (pend2 + 2 + 2)).toInt.toNat + bytes.length) := by
        rw [hoff4, Int.toNat_natCast, hlen_bytes]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hbw; exact hbw
    have heff_mc : LocalEffect m4 m5 os os
        (if storedLen.toNat = 0 then [] else [(pbufBid, pend2 + 2 + 2, pend2 + 2 + 2 + storedLen.toNat)])
        (fun _ => False) (fun _ => False) (fun _ => False) := by
      simp only [hnz, ↓reduceIte]
      have hr0 := LocalEffect.refl m4 os
      have heff4_0 : LocalEffect m4 m4 os os [(pbufBid, pend2 + 2 + 2, pend2 + 2 + 2 + storedLen.toNat)]
          (fun _ => False) (fun _ => False) (fun _ => False) :=
        hr0.mono
          (fun _ _ hin => by rcases hin with ⟨_, hr, _⟩; cases hr)
          (fun _ ht => by rcases ht with ⟨_, hr, _⟩; cases hr)
          (fun _ h => h) (fun _ h => h)
      exact heff4_0.step_memMutRange_gen hmut_mc (by simp [hpblk4])
        (Or.inr ⟨⟨(pbufBid, pend2 + 2 + 2, pend2 + 2 + 2 + storedLen.toNat), .head _, rfl⟩,
          fun i h1 h2 => ⟨(pbufBid, pend2 + 2 + 2, pend2 + 2 + 2 + storedLen.toNat), .head _, rfl, h1, h2⟩⟩)
    refine htail_add m5 heff_mc ⟨pblk5, hpblk5, hwa5.1.2.2.1.trans hprw4, hwa5.1.1 ▸ hpsz4, fun i hi1 hi2 => ?_⟩
    have hbw := hwa5.2 i
    have hin_i : (Int64.ofNat (pend2 + 2 + 2)).toInt.toNat ≤ i ∧
        i < (Int64.ofNat (pend2 + 2 + 2)).toInt.toNat + bytes.length := by
      rw [hoff4, Int.toNat_natCast, hlen_bytes]; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hin_i)] at hbw
    rw [hoff4, Int.toNat_natCast] at hbw
    have hidx : i - (pend2 + 2 + 2) < storedLen.toNat := by omega
    rw [hbw]
    have hget : bytes[i - (pend2 + 2 + 2)]?.getD MemByte.undef = bblk.bytes (bo.toInt.toNat + (i - (pend2 + 2 + 2))) := by
      simp [bytes, hidx]
    rw [hget]
    exact hbytes_b (i - (pend2 + 2 + 2)) hidx
  · have hz : storedLen.toNat = 0 := by rw [Classical.not_not.mp heq0]; rfl
    rcases sh24.pbufBlk with ⟨pblk4, hpblk4, hprw4, hpsz4, _⟩
    refine htail_add m4 (by simp only [hz, ↓reduceIte]; exact LocalEffect.refl m4 os)
      ⟨pblk4, hpblk4, hprw4, hpsz4, fun i hi1 hi2 => by omega⟩

noncomputable def trStoredBlockRawSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn__tr_stored_block (TrStoredBlockRawPre prog) (TrStoredBlockRawPost prog) := by
  let fbw := biWindupSpec h userExt
  refine FrozenCallSpec.of_vcFn_localEffect
    (Zlib.Proof.SpecEnv.insert (treesBaseSpecs h userExt) fbw.spec)
    treesTU_fn__tr_stored_block trStoredBlockAnn
    (TrStoredBlockRawPre prog) (TrStoredBlockRawPost prog)
    h.prog_fns__tr_stored_block trStoredBlockAnn_erase
    (fun p hp => by simp [treesTU_fn__tr_stored_block] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (trStoredBlockRaw_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨stBid, pbufBid, _, _, _, pbsz, pend, biBuf, biValid, rfl, _, _, hs0, hpb, _, _, _, ⟨pblk, hpblk, _⟩, _⟩
      ⟨_, _, stBid', pbufBid', _, _, _, _, _, _, _, harg, _, _, _, _, _, sh⟩
    injection harg with hptr _; injection hptr with hsb _; rcases hsb with rfl
    have hst_not : stBid ∉ bs := hslot.not_mem_of_some hs0.blk_some.choose_spec
    have hpbuf_not : pbufBid ∉ bs := hslot.not_mem_of_some hpblk
    have hst_eq := hslot.agree stBid hst_not
    have hpb_m := (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb
    have hpb' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_eq : pbufBid' = pbufBid := by
      obtain ⟨s0, hs0b⟩ := hs0.blk_some
      have hs_m : m.blocks stBid = some s0 := hst_eq.trans hs0b
      have hpb_init : Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
          some (.ptr pbufBid' 0) := by
        have := sh.readVal_st_unchanged_range hs_m (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
          (fun i hi => outsideStFields_of_bitStream
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
        rw [← this]; simpa using hpb'
      have heq := hpb_init.symm.trans hpb_m; injection heq with hp; exact (Val.ptr.inj hp).1
    rcases hpb_eq.symm with rfl
    refine ⟨[], fun b => b = stBid ∨ b = pbufBid, fun _ => False, fun _ => False, sh.eff_blocks_both,
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => by rcases h with h1 | h2; exact hst_not (h1 ▸ hx); exact hpbuf_not (h2 ▸ hx)⟩⟩
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨hrv, hos, stBid, pbufBid, bufPtr, storedLen, last, pbsz, pend, biBuf, biValid,
        harg, hpend, hbb, hbv, hbv16, ⟨bu, hbu⟩, sh⟩
    exact ⟨hrv, hos, stBid, pbufBid, bufPtr, storedLen, last, pbsz, pend, biBuf, biValid,
      harg, hpend, hbb, hbv, hbv16,
      ⟨bu, (readIntField?_congr_block prog.tags (hblks stBid)).trans hbu⟩, sh.of_mem_ext hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨stBid, pbufBid, bufPtr, storedLen, last, pbsz, pend, biBuf, biValid,
        rfl, hlast, hne, hs0, hpb, hpend, hbb, hbv, ⟨pblk, hpblk, hprw, hpsz⟩,
        hroom, hbv16, hpbsz_lt, hbuf⟩
    have hst_eq := hslot.agree stBid (hslot.not_mem_of_some hs0.blk_some.choose_spec)
    have hpb_eq := hslot.agree pbufBid (hslot.not_mem_of_some hpblk)
    refine ⟨stBid, pbufBid, bufPtr, storedLen, last, pbsz, pend, biBuf, biValid,
      rfl, hlast, hne, hs0.of_blocks_eq hst_eq,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpend,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hbb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hbv,
      ⟨pblk, hpb_eq.trans hpblk, hprw, hpsz⟩, hroom, hbv16, hpbsz_lt, ?_⟩
    rcases hbuf with hz | ⟨⟨bb, bo, bblk, hbp, hbb_c, hin, hby⟩, hdisj⟩
    · exact Or.inl hz
    · have hbb_eq := hslot.agree bb (hslot.not_mem_of_some hbb_c)
      exact Or.inr ⟨⟨bb, bo, bblk, hbp, hbb_eq.trans hbb_c, hin, hby⟩, hdisj⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨stBid, pbufBid, _, _, _, _, _, _, _, rfl, _, _, hs0, hpb, _, _, _, ⟨pblk, hpblk, _⟩, _⟩
      ⟨hrv, hos, stBid', pbufBid', bufPtr, storedLen, last, pbsz', pend', biBuf', biValid',
        harg, hpend', hbb', hbv', hbv16', ⟨bu, hbu⟩, sh⟩
    injection harg with hptr htl1; injection hptr with hsb _; rcases hsb with rfl
    have hst_not : stBid ∉ bs := hslot.not_mem_of_some hs0.blk_some.choose_spec
    have hpbuf_not : pbufBid ∉ bs := hslot.not_mem_of_some hpblk
    have hst_eq := hslot.agree stBid hst_not
    have hst_d := dropBlks_blocks_not_mem m_after bs hst_not
    have hpb_eq : pbufBid' = pbufBid := by
      have hpb_m := (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb
      have hpb' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
      obtain ⟨s0, hs0b⟩ := hs0.blk_some
      have hs_m : m.blocks stBid = some s0 := hst_eq.trans hs0b
      have hpb_init : Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
          some (.ptr pbufBid' 0) := by
        have := sh.readVal_st_unchanged_range hs_m (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
          (fun i hi => outsideStFields_of_bitStream
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
        rw [← this]; simpa using hpb'
      have heq := hpb_init.symm.trans hpb_m; injection heq with hp; exact (Val.ptr.inj hp).1
    rcases hpb_eq.symm with rfl
    exact ⟨hrv, hos, stBid, pbufBid, bufPtr, storedLen, last, pbsz', pend', biBuf', biValid',
      congrArg (Val.ptr stBid 0 :: ·) htl1,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hpend',
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hbb',
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hbv',
      hbv16', ⟨bu, (readIntField?_congr_block prog.tags hst_d).trans hbu⟩,
      sh.dropBlks_step hslot hst_not hpbuf_not⟩

/-! ### 3.6 Public `DeflateStateInv`-Level Specs (`_tr_flush_bits`, `_tr_align`, `_tr_stored_block`) -/

private theorem not_mem_bs_of_heap {bs : List BlockId} {m_clean m : Mem} {b : BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hheap : ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap) : b ∉ bs := fun hm => by
  obtain ⟨sb, hsb, hsk⟩ := hslot.is_stack b hm
  obtain ⟨hb0, hhb0, hhk0⟩ := hheap
  rw [hhb0] at hsb; cases hsb; rw [hhk0] at hsk; cases hsk

theorem _root_.Zlib.Proof.DeflateStateRestTail.congr_blocks {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (h : DeflateStateRestTail tags m1 dw) :
    DeflateStateRestTail tags m2 dw := by
  rcases h with ⟨⟨hgz, hmatch⟩, hhash, hidle⟩
  refine ⟨⟨?_, ?_⟩, hhash.congr_blocks hst hhd hprv, hidle.congr_block hst⟩
  · intro hnull st hst_f
    rw [readField?_congr_block tags hst] at hnull
    rw [readIntField?_congr_block tags hst] at hst_f
    exact hgz hnull st hst_f
  · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] at f1 f2 f3 f4 f5 f6 f7 f8 f9
    exact hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9

abbrev TrFlushBitsPre' := @TrFlushBitsPre

private def trFlushBitsAnn : AnnStmt :=
  annotateCStmt {} treesTU_fn__tr_flush_bits.body

private theorem trFlushBitsAnn_erase :
    trFlushBitsAnn.erase = treesTU_fn__tr_flush_bits.body :=
  erase_annotateCStmt {} treesTU_fn__tr_flush_bits.body

theorem trFlushBits_vcFn' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    let fbf := biFlushSpec h userExt
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbf.spec)
      treesTU_fn__tr_flush_bits trFlushBitsAnn
      (TrFlushBitsPre' prog gEnv m0 os0) (FrozenTrFlushBitsPost prog gEnv m0 os0) := by
  intro fbf
  have hctr : (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbf.spec).toContracts
      "bi_flush" = some fbf.spec.toCallContract := by
    rw [SpecEnv.toContracts_apply, ← show fbf.spec.sym = "bi_flush" from fbf.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, sPtr, strmPtr, sb, soff, dw, bv, pend, pbsz, rfl, rfl, rfl,
    hinv, hrest, hsb, hbv, hpend, hpbsz, hpo8, hsn8, h16, h8⟩
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, _⟩ :=
    deflateCore_bitStream_setup h hinv hpend hbv hpbsz
  dsimp only [treesTU_fn__tr_flush_bits, trFlushBitsAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk,
    vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_bi_flush ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨fbf.sym_eq.symm, fbf.retTy_eq.symm, by rw [fbf.paramTys_eq], fbf.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m fbf.spec.paramTys fbf.spec.variadic
      [(.ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr dw.stBid 0] := by
    rw [fbf.paramTys_eq, fbf.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨dw.stBid, 0, rfl⟩)
  rw [hco]; dsimp only; rw [fbf.pre_eq]
  refine ⟨⟨dw.stBid, dw.pbufBid, pbsz, pend, biBuf, bv, rfl, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv,
    ⟨pblk, hpblk, hprw, hpsz⟩, hple, hbv16, h16, h8⟩, ?_⟩
  intro rv m' os' hpost
  rw [fbf.post_eq] at hpost
  rcases hpost with ⟨rfl, hos', stBid', pbufBid', pbsz', pend', biBuf', bv', biBuf2, harg,
    hpend_rv', hbb_rv', hbv_rv', _, h8_bb, sh⟩
  rcases hos'.symm with rfl
  injection harg with hp; injection hp with hsb_eq _; rcases hsb_eq with rfl
  have hpend_eq : pend' = pend := by
    have heq := hpend_rv'.symm.trans hpend_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toNat hbv_eq
    have hlt1 : pend' < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
    have hlt2 : pend < 2 ^ 64 := by have := sh.pbszLt; omega
    simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    exact h1
  rcases hpend_eq.symm with rfl
  have hbv_eq : bv' = bv := by
    have heq := hbv_rv'.symm.trans hbv_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toInt hbv_eq
    simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1
    omega
  rcases hbv_eq.symm with rfl
  have hbb_eq : biBuf' = biBuf := by
    have heq := hbb_rv'.symm.trans hbb_rv; cases heq; rfl
  rcases hbb_eq.symm with rfl
  have hpbuf_eq : pbufBid' = dw.pbufBid := by
    obtain ⟨s0, hs0b⟩ := hstAt.blk_some
    have hpb' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_init : Sem.readVal prog.tags m dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr pbufBid' 0) := by
      have := sh.readVal_st_unchanged_range hs0b (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
        (fun i hi => outsideStFields_of_bitStream
          (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl <;> simp)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
      rw [← this]; simpa using hpb'
    have heq := hpb_init.symm.trans hpb_rv; injection heq with hptr; exact (Val.ptr.inj hptr).1
  rcases hpbuf_eq.symm with rfl
  have hpbsz_lt : pbsz < 2 ^ 63 := by
    rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, _, _, _, _, _, _, _, _, _, _, _,
      _, hpbs0, _, _, _, _, _, _, _, _, _, _, _, _, _, hl32k, hpbs_eq, _⟩
    have : pbufSize = pbsz := Option.some.inj (hpbs0.symm.trans hpbsz); omega
  let bv' : Nat := if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv
  let delta : Nat := if bv = 16 then 2 else if 8 ≤ bv then 1 else 0
  have hple' : pend + delta ≤ pbsz := by
    dsimp only [delta]
    by_cases h16c : bv = 16
    · simp only [h16c, ↓reduceIte]; exact h16 (by omega)
    · simp only [h16c, ↓reduceIte]
      by_cases h8c : 8 ≤ bv
      · simp only [h8c, ↓reduceIte]; exact h8 h8c
      · simp only [h8c, ↓reduceIte]; omega
  have sh' : BitStreamHeap prog.tags m os m' os dw.stBid dw.pbufBid pbsz pend (pend + delta)
      biBuf2 bv' ["bi_buf", "bi_valid", "pending"] :=
    sh.with_pbsz hpblk hple' hpsz hpbsz_lt
  have hbv'_lt8 : bv' < 8 := by
    dsimp only [bv']
    by_cases h16c : bv = 16
    · simp only [h16c, ↓reduceIte]; decide
    · simp only [h16c, ↓reduceIte]
      by_cases h8c : 8 ≤ bv
      · simp only [h8c, ↓reduceIte]; omega
      · simp only [h8c, ↓reduceIte]; omega
  have h8_of_lt : pend < pend + delta → 8 ≤ bv := by
    intro hlt; dsimp only [delta] at hlt
    by_cases h16c : bv = 16
    · omega
    · simp only [h16c, ↓reduceIte] at hlt
      by_cases h8c : 8 ≤ bv
      · exact h8c
      · simp only [h8c, ↓reduceIte] at hlt; omega
  have hinv' := sh'.to_deflateStateInv h hinv hrest hsb
    (fun w hw => by simp at hw ⊢; rcases hw with rfl | rfl | rfl <;> simp)
    hpbsz hpend (fun hlt => hpo8 (h8_of_lt hlt)) (fun hlt => Or.inl (hsn8 (h8_of_lt hlt)))
    hbv'_lt8 (fun hc => by simp at hc)
  have hlib' := sh'.libGlobalsOk hlib
  have hcomp := internalStateSchemaComplete_of_init h
  obtain ⟨sblk0, hsblk0, hsk0, _, _, _⟩ := hinv.2.1
  have hpb_heap : ∃ pb, m.blocks dw.pbufBid = some pb ∧ pb.kind = .heap := by
    obtain ⟨pb, hpb, hpk, _⟩ := hinv.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
    exact ⟨pb, hpb, hpk⟩
  have hpend'_rd : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" =
      some (pend + delta) := by
    unfold readNatField?
    rw [sh'.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt (by omega : pend + delta < 2 ^ 64)]
  have hbv'_rd : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv' := by
    unfold readNatField?
    rw [sh'.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)]
    simp only [bind, Option.bind, IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hti : (BitVec.ofInt IntKind.i32.bits (bv' : Int)).toInt = (bv' : Int) := by
      simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hti, ite_eq_left (by omega)]; rfl
  have hbb_unch : bv < 8 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_buf" =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf" := by
    intro hlt8
    rw [sh'.sAt.readField?_eq rfl fd_bi_buf (by vc_field_vals_tac), h8_bb hlt8]
    have hfl := (internalStateLayoutOK_of_init h).fieldLayoutSome _ (StructSchema.field?_mem fd_bi_buf).1
    dsimp only [internalStateSchema] at hfl
    unfold readField?; simp only [hfl, bind, Option.bind]
    exact (by simpa [bv_toInt_zero] using hbb_rv : _ = some (Val.int .u16 biBuf)).symm
  have hun : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => sh'.readField?_unchanged hcomp hsblk0 hnf
  have hsub : ∀ b, (b = dw.stBid ∨ (pend < pend + delta ∧ b = dw.pbufBid)) →
      (b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid)) := by
    rintro b (rfl | ⟨hlt, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h8_of_lt hlt, rfl⟩
  dsimp only [SymState.exitBlock, SymState.exitFn]
  simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  exact ⟨⟨rfl, rfl, hlib', .ptr dw.stBid 0, .ptr sb soff, dw, pend, pend + delta, bv, bv',
      rfl, rfl, hinv, hinv', hpend, hpend'_rd, hbv, hbv'_rd, rfl, rfl, hbb_unch, hun,
      sh'.framePreserved hsub, sh'.stackPostPreserved ⟨sblk0, hsblk0, hsk0⟩ hpb_heap, sh'.noHeapLeak⟩,
    dw, bv, rfl, hbv, sh'.eff_blocks.mono (fun _ _ h => h) (fun _ h => h) hsub (fun _ h => h)⟩

noncomputable def trFlushBitsSpec' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn__tr_flush_bits (TrFlushBitsPre' prog gEnv m0 os0) (FrozenTrFlushBitsPost prog gEnv m0 os0) := by
  let fbf := biFlushSpec h userExt
  refine FrozenCallSpec.of_vcFn_localEffect
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbf.spec)
    treesTU_fn__tr_flush_bits trFlushBitsAnn
    (TrFlushBitsPre' prog gEnv m0 os0) (FrozenTrFlushBitsPost prog gEnv m0 os0)
    h.prog_fns__tr_flush_bits trFlushBitsAnn_erase
    (fun p hp => by simp [treesTU_fn__tr_flush_bits] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    ?heff ?hext ?hpre ?hdrop (trFlushBits_vcFn' h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot _
      ⟨⟨_, _, _, _, _, dw, _, _, bv, _, _, _, hinv_m, _, _, _, _, _, _, _, _, _, hfp, _, _⟩,
       _, _, _, _, heff⟩
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.2.1; ⟨b0, hb0, hk0⟩)
    have hpb_not : dw.pbufBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList]); ⟨b0, hb0, hk0⟩)
    refine ⟨[], fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid), fun _ => False, fun _ => False,
      localEffect_tighten_of_framePreserved heff hfp,
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, ?_⟩⟩
    rintro (rfl | ⟨_, rfl⟩)
    · exact hst_not hx
    · exact hpb_not hx
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨⟨hrv, hos, hlib', sPtr, strmPtr, dw, pend, pend', bv, bv', harg, hsp, hinv0, hinv1,
        hp0, hp1, hbv0, hbv1, hbv_eq, hp_eq, hbb_un, hun, hfp, hspost, hnhl⟩,
       dw2, bv2, harg2, hbv2, heff⟩
    rcases hsp with rfl
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv1.1.2.2.1; simp [readField?] at this
    refine ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib', .ptr dw.stBid 0, .ptr sb soff, dw,
        pend, pend', bv, bv', harg, rfl, hinv0, deflateStateInv_congr_all hblks hinv1,
        hp0, (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hp1,
        hbv0, (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hbv1,
        hbv_eq, hp_eq,
        fun hlt => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hbb_un hlt),
        fun fld hnf => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hun fld hnf),
        FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hnb hblks hspost,
        NoHeapLeak.congr_blocks_right hblks hnhl⟩,
      dw2, bv2, harg2, hbv2, localEffect_of_mem_ext heff hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨hlib, sPtr, strmPtr, sb, soff, dw, bv, pend, pbsz, rfl, rfl, rfl, hinv, hrest, hsb,
        hbv, hpend, hpbsz, hpo8, hsn8, h16, h8⟩
    have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hinv.2.1.choose_spec.1)
    have hhd_eq := hslot.agree dw.headBid
      (hslot.not_mem_of_some (hinv.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])).choose_spec.1)
    have hprv_eq := hslot.agree dw.prevBid
      (hslot.not_mem_of_some (hinv.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])).choose_spec.1)
    exact ⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, bv, pend, pbsz,
      rfl, rfl, rfl, stackSlotExt_deflateStateInvCore h hslot hinv,
      hrest.congr_blocks hst_eq hhd_eq hprv_eq, hsb,
      (readNatField?_congr_block prog.tags hst_eq).trans hbv,
      (readNatField?_congr_block prog.tags hst_eq).trans hpend,
      (readNatField?_congr_block prog.tags hst_eq).trans hpbsz,
      fun h8' => (readField?_congr_block prog.tags hst_eq).trans (hpo8 h8'),
      fun h8' => (readNatField?_congr_block prog.tags hst_eq).trans (hsn8 h8'), h16, h8⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk
      ⟨hlib_c, _, _, sb_c, soff_c, dw_c, _, _, _, harg_c, rfl, rfl, hinv_c, _⟩
      ⟨⟨hrv, hos, hlib_a, sPtr, strmPtr, dw, pend, pend', bv, bv', harg, hsp, hinv_m, hinv_a,
        hp_m, hp_a, hbv_m, hbv_a, hbv_eq, hp_eq, hbb_un, hun, hfp, hspost, hnhl⟩,
       _, _, _, _, heff⟩
    rcases hsp with rfl
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.2.1; ⟨b0, hb0, hk0⟩)
    have hst_c : m.blocks dw.stBid = m_clean.blocks dw.stBid := hslot.agree dw.stBid hst_not
    have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
      dropBlks_blocks_not_mem m_after bs hst_not
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv_m.2.2.1; simp [readField?] at this
    have hsb_not : sb ∉ bs := by
      have hst_eq_c : dw.stBid = dw_c.stBid := by
        rw [harg_c] at harg; injection harg with hp; exact ((Val.ptr.inj hp).1).symm
      have hstrm_eq : (.ptr sb soff : Val) = .ptr sb_c soff_c := by
        have h1 := hinv_m.2.2.2.2.2.2.2.1
        rw [hst_eq_c, readField?_congr_block prog.tags (hslot.agree dw_c.stBid (hslot.not_mem_of_some hinv_c.2.1.choose_spec.1))] at h1
        exact Option.some.inj (h1.symm.trans hinv_c.2.2.2.2.2.2.2.1)
      injection hstrm_eq with hsb_eq _; subst hsb_eq
      exact hslot.not_mem_of_some (Option.isSome_iff_exists.mp (DeflateStateInvCore.strm_blk_some h hinv_c)).choose_spec
    have hinv_c' := stackSlotExt_deflateStateInvCore_back hslot hsb_not hinv_m
    have hinv_d := stackSlotExt_drop_deflateStateInv hslot hstk hsb_not hinv_a
    have hlib_d := hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a)
    have heff_d := (localEffect_tighten_of_framePreserved heff hfp).post_drop hslot (fun _ _ h => h)
    have hbv_c : readNatField? prog.tags m_clean (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv :=
      (readNatField?_congr_block prog.tags hst_c.symm).trans hbv_m
    exact ⟨⟨hrv, hos, hos ▸ hlib_d, .ptr dw.stBid 0, .ptr sb soff, dw, pend, pend', bv, bv',
        harg, rfl, hinv_c', hinv_d,
        (readNatField?_congr_block prog.tags hst_c.symm).trans hp_m,
        (readNatField?_congr_block prog.tags hst_d).trans hp_a,
        hbv_c, (readNatField?_congr_block prog.tags hst_d).trans hbv_a,
        hbv_eq, hp_eq,
        fun hlt => (readField?_congr_block prog.tags hst_d).trans ((hbb_un hlt).trans (readField?_congr_block prog.tags hst_c)),
        fun fld hnf => (readField?_congr_block prog.tags hst_d).trans ((hun fld hnf).trans (readField?_congr_block prog.tags hst_c)),
        FramePreserved.dropBlks_step hslot hfp, StackPostPreserved.dropBlks_step hslot hspost,
        hslot.drop_noHeapLeak hnhl⟩,
      dw, bv, harg, hbv_c, heff_d⟩

abbrev TrAlignPre' := @TrAlignPre

private def trAlignAnn : AnnStmt :=
  annotateCStmt {} treesTU_fn__tr_align.body

private theorem trAlignAnn_erase :
    trAlignAnn.erase = treesTU_fn__tr_align.body :=
  erase_annotateCStmt {} treesTU_fn__tr_align.body

private theorem align_pend_arith (pend bv : Nat) (hbv : bv ≤ 16) :
    let pend1 := if 16 - 3 < bv then pend + 2 else pend
    let bv1 := if 16 - 3 < bv then bv + 3 - 16 else bv + 3
    let pend2 := if 16 - 7 < bv1 then pend1 + 2 else pend1
    let bv2 := if 16 - 7 < bv1 then bv1 + 7 - 16 else bv1 + 7
    let delta3 := if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0
    pend2 + delta3 ≤ pend + 4 := by
  dsimp only
  by_cases h1 : 16 - 3 < bv
  · simp only [h1, ↓reduceIte]
    have h2 : ¬ (16 - 7 < bv + 3 - 16) := by omega
    simp only [h2, ↓reduceIte]
    have h3 : bv + 3 - 16 + 7 ≠ 16 := by omega
    simp only [h3, ↓reduceIte]
    by_cases h4 : 8 ≤ bv + 3 - 16 + 7 <;> simp only [h4, ↓reduceIte] <;> omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 16 - 7 < bv + 3
    · simp only [h2, ↓reduceIte]
      have h3 : bv + 3 + 7 - 16 ≠ 16 := by omega
      have h4 : ¬ (8 ≤ bv + 3 + 7 - 16) := by omega
      simp only [h3, h4, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : bv + 3 + 7 = 16
      · simp only [h3, ↓reduceIte]; omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : 8 ≤ bv + 3 + 7 <;> simp only [h4, ↓reduceIte] <;> omega

private theorem readNatField?_bi_valid_of_core {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {strmPtr : Val} {dw : DeflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCore prog.tags gEnv m strmPtr dw) :
    ∃ bv : Nat, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv := by
  rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _,
    _, biValid0, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hbv0, _,
    _, _, _, _, _, _, hbv_lo, hbv_hi, _⟩
  have ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema (internalStateLayoutOK_of_init h) rfl fd_bi_valid rfl hbv0
  have hfl : fieldLayout? prog.tags (.structTy "internal_state") "bi_valid" = some (5940, .int .i32) := by
    have h0 := (internalStateLayoutOK_of_init h).fieldLayoutSome _ (StructSchema.field?_mem fd_bi_valid).1
    rwa [show internalStateSchema.ty = .structTy "internal_state" from rfl] at h0
  refine ⟨biValid0.toNat, ?_⟩
  unfold readNatField? readField?; simp only [hfl, bind, Option.bind]
  rw [hrv]; simp only [IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hti : (BitVec.ofInt IntKind.i32.bits biValid0).toInt = biValid0 := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [hti, hbv_lo, ↓reduceIte]

private theorem trAlign_finish_bi_flush {prog : Prog} {gEnv : Env} {m0 m m2 : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {pend pbsz bv pend1 bv1 pend2 bv2 : Nat} {biBuf2 : BV16} {written2 : List String}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hsb : sb ∉ dw.ownedList)
    (hpo0 : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hsn0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hpend : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hpbsz : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz)
    (hroom10 : pend + 10 ≤ pbsz) (hne : dw.stBid ≠ dw.pbufBid) (hbv16 : bv ≤ 16) (hpbsz_lt : pbsz < 2 ^ 63)
    (hpend1_def : (if 16 - 3 < bv then pend + 2 else pend) = pend1)
    (hbv1_def : (if 16 - 3 < bv then bv + 3 - 16 else bv + 3) = bv1)
    (hpend2_def : (if 16 - 7 < bv1 then pend1 + 2 else pend1) = pend2)
    (hbv2_def : (if 16 - 7 < bv1 then bv1 + 7 - 16 else bv1 + 7) = bv2)
    (hw2 : ∀ w ∈ written2, w ∈ (["bi_buf", "bi_valid", "pending"] : List String))
    (sh2 : BitStreamHeap prog.tags m os m2 os dw.stBid dw.pbufBid pbsz pend pend2 biBuf2 bv2 written2) :
    let fbf := biFlushSpec h userExt
    let r0 : RegEnv := [("s", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]
    vcStmtListGen true prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbf.spec).toContracts
      gEnv .void
      { normal := fun s' => FrozenTrAlignLocalPost prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void
          (s'.exitBlock r0.length 0).exitFn (s'.exitBlock r0.length 0).os,
        onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := fun rv m' os' => FrozenTrAlignLocalPost prog gEnv m0 os0 m os [.ptr dw.stBid 0] rv m' os' }
      { regs := r0, stack := [], mem := m2, os := os }
      [AnnStmt.expr (.call (.var "bi_flush") [.var "s"])] := by
  intro fbf r0
  have hctr : (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbf.spec).toContracts
      "bi_flush" = some fbf.spec.toCallContract := by
    rw [SpecEnv.toContracts_apply, ← show fbf.spec.sym = "bi_flush" from fbf.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  have hpend1_le : pend1 ≤ pend + 2 := by
    rw [← hpend1_def]; by_cases h1 : 16 - 3 < bv <;> simp only [h1, ↓reduceIte] <;> omega
  have hbv1_le : bv1 ≤ 16 := by
    rw [← hbv1_def]; by_cases h1 : 16 - 3 < bv <;> simp only [h1, ↓reduceIte] <;> omega
  have hpend2_le : pend2 ≤ pend + 4 := by
    rw [← hpend2_def]; by_cases h1 : 16 - 7 < bv1 <;> simp only [h1, ↓reduceIte] <;> omega
  have hbv2_le : bv2 ≤ 16 := by
    rw [← hbv2_def]; by_cases h1 : 16 - 7 < bv1 <;> simp only [h1, ↓reduceIte] <;> omega
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_bi_flush ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨fbf.sym_eq.symm, fbf.retTy_eq.symm, by rw [fbf.paramTys_eq], fbf.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  simp only [r0, RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m2 fbf.spec.paramTys fbf.spec.variadic
      [(.ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr dw.stBid 0] := by
    rw [fbf.paramTys_eq, fbf.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨dw.stBid, 0, rfl⟩)
  rw [hco]; dsimp only; rw [fbf.pre_eq]
  rcases sh2.pbufBlk with ⟨pblk2, hpblk2, hprw2, hpsz2, _⟩
  have hpb2_rv : Sem.readVal prog.tags m2 dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr dw.pbufBid 0) := by
    simpa [bv_toInt_zero] using sh2.sAt.readField fd_pending_buf (by vc_field_vals_tac)
  have hpend2_rv : Sem.readVal prog.tags m2 dw.stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend2)) := by
    simpa [bv_toInt_zero] using sh2.sAt.readField fd_pending (by vc_field_vals_tac)
  have hbb2_rv : Sem.readVal prog.tags m2 dw.stBid 5936 (.typedef "ush" (.int .u16)) =
      some (.int .u16 biBuf2) := by
    simpa [bv_toInt_zero] using sh2.sAt.readField fd_bi_buf (by vc_field_vals_tac)
  have hbv2_rv : Sem.readVal prog.tags m2 dw.stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits bv2)) := by
    simpa [bv_toInt_zero] using sh2.sAt.readField fd_bi_valid (by vc_field_vals_tac)
  refine ⟨⟨dw.stBid, dw.pbufBid, pbsz, pend2, biBuf2, bv2, rfl, hne,
      sh2.sAt.congr_vals (fun _ _ _ h => by cases h),
      hpb2_rv, hpend2_rv, hbb2_rv, hbv2_rv, ⟨pblk2, hpblk2, hprw2, hpsz2⟩,
      by omega, hbv2_le, fun _ => by omega, fun _ => by omega⟩, ?_⟩
  intro rv m3 os3 hpost
  rw [fbf.post_eq] at hpost
  rcases hpost with ⟨rfl, hos3, stBid', pbufBid', pbsz', pend2', biBuf2', bv2', biBuf3, harg,
    hpend2_rv', hbb2_rv', hbv2_rv', _, _, sh_bf⟩
  rcases hos3.symm with rfl
  injection harg with hp; injection hp with hsb_eq _; rcases hsb_eq with rfl
  have hpend2_eq : pend2' = pend2 := by
    have heq := hpend2_rv'.symm.trans hpend2_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toNat hbv_eq
    have hlt1 : pend2' < 2 ^ 64 := by have := sh_bf.pendLe; have := sh_bf.pbszLt; omega
    have hlt2 : pend2 < 2 ^ 64 := by omega
    simp only [IntKind.bits, BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    exact h1
  rcases hpend2_eq.symm with rfl
  have hbv2_eq : bv2' = bv2 := by
    have heq := hbv2_rv'.symm.trans hbv2_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toInt hbv_eq
    simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1
    omega
  rcases hbv2_eq.symm with rfl
  have hpbuf_eq : pbufBid' = dw.pbufBid := by
    obtain ⟨s2b, hs2b⟩ := sh2.sAt.blk_some
    have hpb3' := sh_bf.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_init : Sem.readVal prog.tags m2 dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr pbufBid' 0) := by
      have := sh_bf.readVal_st_unchanged_range hs2b (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
        (fun i hi => outsideStFields_of_bitStream
          (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl <;> simp)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
      rw [← this]; simpa using hpb3'
    have heq := hpb_init.symm.trans hpb2_rv; injection heq with hptr; exact (Val.ptr.inj hptr).1
  rcases hpbuf_eq.symm with rfl
  generalize hdelta3_def : (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0) = delta3 at sh_bf
  generalize hbv3_def : (if bv2 = 16 then 0 else if 8 ≤ bv2 then bv2 - 8 else bv2) = bv3 at sh_bf
  have hpend_bound : pend2 + delta3 ≤ pend + 4 := by
    rw [← hdelta3_def, ← hbv2_def, ← hpend2_def, ← hbv1_def, ← hpend1_def]
    exact align_pend_arith pend bv hbv16
  have hsh_bf' := sh_bf.with_pbsz hpblk2 (by omega) hpsz2 hpbsz_lt
  have sh_all := (sh2.trans hsh_bf').widen_written (w2 := ["bi_buf", "bi_valid", "pending"]) (fun w hw => by
    rcases List.mem_append.mp hw with hw2' | hw_bf
    · exact hw2 w hw2'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_bf ⊢; exact hw_bf)
  have hbv3_lt8 : bv3 < 8 := by
    rw [← hbv3_def]; by_cases h16c : bv2 = 16
    · simp only [h16c, ↓reduceIte]; decide
    · simp only [h16c, ↓reduceIte]
      by_cases h8c : 8 ≤ bv2 <;> simp only [h8c, ↓reduceIte] <;> omega
  have hinv' := sh_all.to_deflateStateInv h hinv.1 hinv.2.toRestTail hsb
    (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl <;> simp)
    hpbsz hpend (fun _ => hpo0) (fun _ => Or.inl hsn0) hbv3_lt8 (fun hc => by simp at hc)
  have hlib' := sh_all.libGlobalsOk hlib
  have hcomp := internalStateSchemaComplete_of_init h
  obtain ⟨sblk0, hsblk0, hsk0, _, _, _⟩ := hinv.1.2.1
  have hpb_heap : ∃ pb, m.blocks dw.pbufBid = some pb ∧ pb.kind = .heap := by
    obtain ⟨pb, hpb, hpk, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
    exact ⟨pb, hpb, hpk⟩
  have hpend3_rd : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "pending" =
      some (pend2 + delta3) := by
    unfold readNatField?
    rw [sh_all.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt (by omega : pend2 + delta3 < 2 ^ 64)]
  have hpend_lo : pend + 1 ≤ pend2 + delta3 := by
    have a1 : (16 - 3 < bv ∧ pend1 = pend + 2 ∧ bv1 = bv + 3 - 16) ∨ (¬ 16 - 3 < bv ∧ pend1 = pend ∧ bv1 = bv + 3) := by
      by_cases hc : 16 - 3 < bv <;> simp only [hc, ↓reduceIte] at hpend1_def hbv1_def <;> omega
    have a2 : (16 - 7 < bv1 ∧ pend2 = pend1 + 2 ∧ bv2 = bv1 + 7 - 16) ∨ (¬ 16 - 7 < bv1 ∧ pend2 = pend1 ∧ bv2 = bv1 + 7) := by
      by_cases hc : 16 - 7 < bv1 <;> simp only [hc, ↓reduceIte] at hpend2_def hbv2_def <;> omega
    have a3 : (bv2 = 16 ∧ delta3 = 2) ∨ (bv2 ≠ 16 ∧ 8 ≤ bv2 ∧ delta3 = 1) ∨ (bv2 ≠ 16 ∧ ¬ 8 ≤ bv2 ∧ delta3 = 0) := by
      by_cases hc : bv2 = 16
      · simp only [hc, ↓reduceIte] at hdelta3_def; omega
      · by_cases hc2 : 8 ≤ bv2 <;> simp only [hc, hc2, ↓reduceIte] at hdelta3_def <;> omega
    omega
  have hbv3_rd : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some (bv3 : Int) :=
    sh_all.sAt.readIntField?_i32 (fld := "bi_valid") (hv := by vc_field_vals_tac)
      (hz := by simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega))
  dsimp only [SymState.exitBlock, SymState.exitFn, r0]
  simp only [List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  exact ⟨⟨rfl, rfl, hlib', .ptr dw.stBid 0, .ptr sb soff, dw, pend, pend2 + delta3,
      rfl, rfl, hinv, hinv', hpend, hpend3_rd, hpend_bound, hpend_lo,
      fun bv' hb => by rw [hbv3_rd] at hb; injection hb with hb; omega,
      fun fld hnf => sh_all.readField?_unchanged hcomp hsblk0 hnf,
      sh_all.framePreserved (fun _ h => h.imp id (·.2)),
      sh_all.stackPostPreserved ⟨sblk0, hsblk0, hsk0⟩ hpb_heap, sh_all.noHeapLeak⟩,
    dw, rfl, sh_all.eff_blocks_both⟩

theorem trAlign_vcFn' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    let fbf := biFlushSpec h userExt
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbf.spec)
      treesTU_fn__tr_align trAlignAnn
      (TrAlignPre' prog gEnv m0 os0) (FrozenTrAlignLocalPost prog gEnv m0 os0) := by
  intro fbf
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, sPtr, strmPtr, sb, soff, dw, pend, pbsz, rfl, rfl, rfl, hinv, hsb,
    hpo0, hsn0, hpend, hpbsz, hroom10⟩
  obtain ⟨bv, hbv⟩ := readNatField?_bi_valid_of_core h hinv.1
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16, hpbsz_lt⟩ :=
    deflateCore_bitStream_setup h hinv.1 hpend hbv hpbsz
  have sh0 := BitStreamHeap.init (os := os) hne hstAt hpb_rv hpend_rv hbb_rv hbv_rv ⟨pblk, hpblk, hprw, hpsz⟩ hple hbv16
  obtain ⟨b_slt, blk_slt, hlu_slt, hm0_slt, hro_slt, _, hsz_slt, _, _, hvals_slt⟩ := h.static_ltree_prop
  obtain ⟨fc256, dl256, hfc256_m0, hdl256_m0, hfc256_eq, hdl256_eq, _, _⟩ := hvals_slt 256 (by decide)
  have hfc256_v : fc256 = 0#16 := by rw [hfc256_eq, staticLtreeVals_256.1]
  have hdl256_v : dl256 = 7#16 := by rw [hdl256_eq, staticLtreeVals_256.2]
  have hsz_ct : sizeofTy prog.tags ctDataConstTy = 4 := by
    rw [h.prog_tags_eq, ← C99.Proof.sizeofTy_unqual]; exact sizeofTy_ct_data_s
  dsimp only [treesTU_fn__tr_align, trAlignAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine sh0.vc_send_bits (sVar := "s") rfl (by decide) (by decide) rfl rfl (lenVal := 3) (by decide) (by decide)
    (fun _ => by omega)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, .i32, _, rfl, rfl⟩)
    (by
      rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
      rw [show IntKind.i32.promote = .i32 from rfl]
      dsimp only [valIntNum]
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
      refine ⟨⟨by decide, by decide, by decide, by decide⟩, trivial, trivial, trivial, .i32, _, rfl, by decide⟩)
    (fun m1 biBuf1 sh1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  generalize hpend1_def : (if 16 - 3 < bv then pend + 2 else pend) = pend1 at sh1
  generalize hbv1_def : (if 16 - 3 < bv then bv + 3 - 16 else bv + 3) = bv1 at sh1
  have hpend1_le : pend1 ≤ pend + 2 := by
    rw [← hpend1_def]; by_cases h1 : 16 - 3 < bv <;> simp only [h1, ↓reduceIte] <;> omega
  have hlib1 := sh1.libGlobalsOk hlib
  have hm1_slt : m1.blocks b_slt = some blk_slt := libGlobals_ro_block_eq h hlib1 hm0_slt hro_slt
  have hfc256_m1 : Sem.readVal prog.tags m1 b_slt (Int64.ofNat (0 + 4 * 256 + 0)) (.int .u16) = some (.int .u16 0#16) := by
    rw [readVal_eq_of_blocks_eq prog.tags (hm1_slt.trans hm0_slt.symm), Nat.zero_add, Nat.add_zero, ← hfc256_v]
    exact hfc256_m0
  have hdl256_m1 : Sem.readVal prog.tags m1 b_slt (Int64.ofNat (0 + 4 * 256 + 2)) (.int .u16) = some (.int .u16 7#16) := by
    rw [readVal_eq_of_blocks_eq prog.tags (hm1_slt.trans hm0_slt.symm), Nat.zero_add, ← hdl256_v]
    exact hdl256_m0
  have hroom_s2 : pend1 + 2 ≤ pbsz := by omega
  have hsz_slt_ok : 0 + 4 * 256 ≤ blk_slt.size := by omega
  refine sh1.vc_send_bits (sVar := "s") rfl (by decide) (by decide) rfl rfl (lenVal := 7) (by decide) (by decide)
    (fun _ => hroom_s2)
    (vcExprR_ctData_read (el := ctDataConstTy) h.prog_tags_eq rfl hsz_ct hm1_slt hsz_slt_ok (by decide)
      (Or.inr ⟨rfl, Or.inl rfl, rfl⟩) (by trivial)
      (vcExprR_var_global_array rfl rfl hlu_slt ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
      hdl256_m1 ⟨rfl, .u16, 7#16, rfl, rfl⟩)
    (vcExprR_ctData_read (el := ctDataConstTy) h.prog_tags_eq rfl hsz_ct hm1_slt hsz_slt_ok (by decide)
      (Or.inl ⟨rfl, Or.inl rfl, rfl⟩) (by trivial)
      (vcExprR_var_global_array rfl rfl hlu_slt ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
      hfc256_m1 ⟨rfl, rfl, rfl, .u16, 0#16, rfl, by decide⟩)
    (fun m2 biBuf2 sh2 => ?_)
  dsimp only
  generalize hpend2_def : (if 16 - 7 < bv1 then pend1 + 2 else pend1) = pend2 at sh2
  generalize hbv2_def : (if 16 - 7 < bv1 then bv1 + 7 - 16 else bv1 + 7) = bv2 at sh2
  exact trAlign_finish_bi_flush h userExt hlib hinv hsb hpo0 hsn0 hpend hpbsz hroom10 hne hbv16 hpbsz_lt
    hpend1_def hbv1_def hpend2_def hbv2_def
    (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    sh2

noncomputable def trAlignSpec' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn__tr_align (TrAlignPre' prog gEnv m0 os0) (FrozenTrAlignLocalPost prog gEnv m0 os0) := by
  let fbf := biFlushSpec h userExt
  refine FrozenCallSpec.of_vcFn_localEffect
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbf.spec)
    treesTU_fn__tr_align trAlignAnn
    (TrAlignPre' prog gEnv m0 os0) (FrozenTrAlignLocalPost prog gEnv m0 os0)
    h.prog_fns__tr_align trAlignAnn_erase
    (fun p hp => by simp [treesTU_fn__tr_align] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    ?heff ?hext ?hpre ?hdrop (trAlign_vcFn' h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot _
      ⟨⟨_, _, _, _, _, dw, _, _, _, _, hinv_m, _, _, _, _, _, _, _, hfp, _, _⟩, _, _, heff⟩
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.2.1; ⟨b0, hb0, hk0⟩)
    have hpb_not : dw.pbufBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList]); ⟨b0, hb0, hk0⟩)
    refine ⟨[], fun b => b = dw.stBid ∨ b = dw.pbufBid, fun _ => False, fun _ => False,
      localEffect_tighten_of_framePreserved heff hfp,
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, ?_⟩⟩
    rintro (rfl | rfl); exact hst_not hx; exact hpb_not hx
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨⟨hrv, hos, hlib', sPtr, strmPtr, dw, pend, pend', harg, hsp, hinv0, hinv1,
        hp0, hp1, hple4, hplo, hbvlt, hun, hfp, hspost, hnhl⟩, dw2, harg2, heff⟩
    rcases hsp with rfl
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv1.1.2.2.1; simp [readField?] at this
    refine ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib', .ptr dw.stBid 0, .ptr sb soff, dw,
        pend, pend', harg, rfl, hinv0, deflateStateInv_congr_all hblks hinv1,
        hp0, (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hp1, hple4, hplo,
        fun bv' hb => hbvlt bv' ((readIntField?_congr_block prog.tags (hblks dw.stBid)).symm.trans hb),
        fun fld hnf => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hun fld hnf),
        FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hnb hblks hspost,
        NoHeapLeak.congr_blocks_right hblks hnhl⟩,
      dw2, harg2, localEffect_of_mem_ext heff hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨hlib, sPtr, strmPtr, sb, soff, dw, pend, pbsz, rfl, rfl, rfl, hinv, hsb, hpo0, hsn0, hpend, hpbsz, hroom⟩
    have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hinv.1.2.1.choose_spec.1)
    exact ⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, pend, pbsz,
      rfl, rfl, rfl, stackSlotExt_deflateStateInv h hslot hinv, hsb,
      (readField?_congr_block prog.tags hst_eq).trans hpo0,
      (readNatField?_congr_block prog.tags hst_eq).trans hsn0,
      (readNatField?_congr_block prog.tags hst_eq).trans hpend,
      (readNatField?_congr_block prog.tags hst_eq).trans hpbsz, hroom⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk
      ⟨hlib_c, _, _, sb_c, soff_c, dw_c, _, _, harg_c, rfl, rfl, hinv_c, _⟩
      ⟨⟨hrv, hos, hlib_a, sPtr, strmPtr, dw, pend, pend', harg, hsp, hinv_m, hinv_a,
        hp_m, hp_a, hple4, hplo, hbvlt, hun, hfp, hspost, hnhl⟩, _, _, heff⟩
    rcases hsp with rfl
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.2.1; ⟨b0, hb0, hk0⟩)
    have hst_c := hslot.agree dw.stBid hst_not
    have hst_d := dropBlks_blocks_not_mem m_after bs hst_not
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv_m.1.2.2.1; simp [readField?] at this
    have hsb_not : sb ∉ bs := by
      have hst_eq_c : dw.stBid = dw_c.stBid := by
        rw [harg_c] at harg; injection harg with hp; exact ((Val.ptr.inj hp).1).symm
      have hstrm_eq : (.ptr sb soff : Val) = .ptr sb_c soff_c := by
        have h1 := hinv_m.1.2.2.2.2.2.2.2.1
        rw [hst_eq_c, readField?_congr_block prog.tags (hslot.agree dw_c.stBid (hslot.not_mem_of_some hinv_c.1.2.1.choose_spec.1))] at h1
        exact Option.some.inj (h1.symm.trans hinv_c.1.2.2.2.2.2.2.2.1)
      injection hstrm_eq with hsb_eq _; subst hsb_eq
      exact hslot.not_mem_of_some (Option.isSome_iff_exists.mp (DeflateStateInvCore.strm_blk_some h hinv_c.1)).choose_spec
    have hinv_c' := stackSlotExt_deflateStateInv_back hslot hsb_not hinv_m
    have hinv_d := stackSlotExt_drop_deflateStateInv hslot hstk hsb_not hinv_a
    have hlib_d := hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a)
    have heff_d := (localEffect_tighten_of_framePreserved heff hfp).post_drop hslot (fun _ _ h => h)
    exact ⟨⟨hrv, hos, hos ▸ hlib_d, .ptr dw.stBid 0, .ptr sb soff, dw, pend, pend', harg, rfl, hinv_c', hinv_d,
        (readNatField?_congr_block prog.tags hst_c.symm).trans hp_m,
        (readNatField?_congr_block prog.tags hst_d).trans hp_a, hple4, hplo,
        fun bv' hb => hbvlt bv' ((readIntField?_congr_block prog.tags hst_d).symm.trans hb),
        fun fld hnf => (readField?_congr_block prog.tags hst_d).trans ((hun fld hnf).trans (readField?_congr_block prog.tags hst_c)),
        FramePreserved.dropBlks_step hslot hfp, StackPostPreserved.dropBlks_step hslot hspost,
        hslot.drop_noHeapLeak hnhl⟩,
      dw, harg, heff_d⟩

abbrev TrStoredBlockPre' := @TrStoredBlockPre

theorem trStoredBlock_vcFn' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    let fbw := biWindupSpec h userExt
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (treesBaseSpecs h userExt) fbw.spec)
      treesTU_fn__tr_stored_block trStoredBlockAnn
      (TrStoredBlockPre' prog gEnv m0 os0) (FrozenTrStoredBlockPost prog gEnv m0 os0) := by
  intro fbw
  have hraw := trStoredBlockRaw_vcFn h userExt
  rw [vcFn_void rfl rfl] at hraw ⊢
  rintro m os args hwt hlen ⟨hlib, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw, pend, bv, pbsz,
    rfl, hlast, rfl, rfl, hinv, hsb, hpo0, hsn0, hpend, hbv, hpbsz, hroom, hbuf⟩
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, _, hbv16, hpbsz_lt⟩ :=
    deflateCore_bitStream_setup h hinv.1 hpend hbv hpbsz
  have hraw_pre : TrStoredBlockRawPre prog m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] := by
    refine ⟨dw.stBid, dw.pbufBid, bufPtr, storedLen, last, pbsz, pend, biBuf, bv,
      rfl, hlast, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, ⟨pblk, hpblk, hprw, hpsz⟩,
      hroom, hbv16, hpbsz_lt, ?_⟩
    rcases hbuf with hz | ⟨hrd, hdisj⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hrd, fun b hpb hb => hdisj b hpb (hb.imp id Or.inl)⟩
  have hpost_imp : ∀ rv m' os',
      TrStoredBlockRawPost prog m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] rv m' os' →
      FrozenTrStoredBlockPost prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] rv m' os' := by
    rintro _ m' os' ⟨rfl, hos', stBid', pbufBid', _, storedLen', _, pbsz', pend', _, bv',
      harg, hpend_rv', _, hbv_rv', _, ⟨bu, hbu⟩, sh⟩
    rcases hos'.symm with rfl
    injection harg with hptr htl1; injection hptr with hsb_eq _; rcases hsb_eq with rfl
    injection htl1 with _ htl2; injection htl2 with hsl_eq _; injection hsl_eq with _ hsl_bv
    rcases hsl_bv with rfl
    have hpend_eq : pend' = pend := by
      have heq := hpend_rv'.symm.trans hpend_rv; injection heq with hv; injection hv with _ hbv_eq
      have h1 := congrArg BitVec.toNat hbv_eq
      have hlt1 : pend' < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
      have hlt2 : pend < 2 ^ 64 := by omega
      simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
      exact h1
    rcases hpend_eq.symm with rfl
    have hbv_eq : bv' = bv := by
      have heq := hbv_rv'.symm.trans hbv_rv; injection heq with hv; injection hv with _ hbv_eq
      have h1 := congrArg BitVec.toInt hbv_eq
      simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1
      omega
    rcases hbv_eq.symm with rfl
    have hpbuf_eq : pbufBid' = dw.pbufBid := by
      obtain ⟨s0, hs0b⟩ := hstAt.blk_some
      have hpb' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
      have hpb_init : Sem.readVal prog.tags m dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
          some (.ptr pbufBid' 0) := by
        have := sh.readVal_st_unchanged_range hs0b (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
          (fun i hi => outsideStFields_of_bitStream
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
        rw [← this]; simpa using hpb'
      have heq := hpb_init.symm.trans hpb_rv; injection heq with hptr; exact (Val.ptr.inj hptr).1
    rcases hpbuf_eq.symm with rfl
    let pendEnd := pend + (bv + 10) / 8 + 4 + storedLen.toNat
    have sh' : BitStreamHeap prog.tags m os m' os dw.stBid dw.pbufBid pbsz pend pendEnd 0#16 0
        ["bi_buf", "bi_valid", "bi_used", "pending"] :=
      sh.with_pbsz hpblk hroom hpsz hpbsz_lt
    have hinv' := sh'.to_deflateStateInv h hinv.1 hinv.2.toRestTail hsb
      (fun w hw => by simp at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
      hpbsz hpend (fun _ => hpo0) (fun _ => Or.inl hsn0) (by decide) (fun _ => ⟨bu, hbu⟩)
    have hlib' := sh'.libGlobalsOk hlib
    have hcomp := internalStateSchemaComplete_of_init h
    obtain ⟨sblk0, hsblk0, hsk0, _, _, _⟩ := hinv.1.2.1
    have hpb_heap : ∃ pb, m.blocks dw.pbufBid = some pb ∧ pb.kind = .heap := by
      obtain ⟨pb, hpb, hpk, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
      exact ⟨pb, hpb, hpk⟩
    have hpend'_rd : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some pendEnd := by
      unfold readNatField?
      rw [sh'.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
      simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt (by omega : pendEnd < 2 ^ 64)]
    have hbv'_rd : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some 0 := by
      unfold readIntField?
      rw [sh'.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)]
      rfl
    exact ⟨⟨rfl, rfl, hlib', .ptr dw.stBid 0, bufPtr, storedLen, last, .ptr sb soff, dw,
        pend, bv, pendEnd, rfl, rfl, hinv, hinv', hpend, hbv, hpend'_rd, rfl, hbv'_rd, by omega,
        fun fld hnf => sh'.readField?_unchanged hcomp hsblk0 hnf,
        sh'.framePreserved (fun _ h => h.imp id (·.2)),
        sh'.stackPostPreserved ⟨sblk0, hsblk0, hsk0⟩ hpb_heap, sh'.noHeapLeak⟩,
      dw, rfl, sh'.eff_blocks_both⟩
  have hvc := hraw m os _ hwt hlen hraw_pre
  rw [vcStmt_eq_vcStmtGen] at hvc ⊢
  refine vcStmtGen_mono ?_ hvc
  exact ⟨fun s' hs' => hpost_imp _ _ _ hs', fun _ h => h, fun _ h => h,
    fun rv m' os' hr => hpost_imp rv m' os' hr, fun _ _ h => h⟩

noncomputable def trStoredBlockSpec' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn__tr_stored_block (TrStoredBlockPre' prog gEnv m0 os0) (FrozenTrStoredBlockPost prog gEnv m0 os0) := by
  let fbw := biWindupSpec h userExt
  refine FrozenCallSpec.of_vcFn_localEffect
    (Zlib.Proof.SpecEnv.insert (treesBaseSpecs h userExt) fbw.spec)
    treesTU_fn__tr_stored_block trStoredBlockAnn
    (TrStoredBlockPre' prog gEnv m0 os0) (FrozenTrStoredBlockPost prog gEnv m0 os0)
    h.prog_fns__tr_stored_block trStoredBlockAnn_erase
    (fun p hp => by simp [treesTU_fn__tr_stored_block] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    ?heff ?hext ?hpre ?hdrop (trStoredBlock_vcFn' h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot _
      ⟨⟨_, _, _, _, _, _, _, _, dw, _, _, _, _, _, hinv_m, _, _, _, _, _, _, _, _, hfp, _, _⟩, _, _, heff⟩
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.2.1; ⟨b0, hb0, hk0⟩)
    have hpb_not : dw.pbufBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList]); ⟨b0, hb0, hk0⟩)
    refine ⟨[], fun b => b = dw.stBid ∨ b = dw.pbufBid, fun _ => False, fun _ => False,
      localEffect_tighten_of_framePreserved heff hfp,
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, ?_⟩⟩
    rintro (rfl | rfl); exact hst_not hx; exact hpb_not hx
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨⟨hrv, hos, hlib', sPtr, bufPtr, storedLen, last, strmPtr, dw, pend, bv, pend', harg, hsp,
        hinv0, hinv1, hp0, hbv0, hp1, hpeq, hbv1, h4le, hun, hfp, hspost, hnhl⟩, dw2, hhd2, heff⟩
    rcases hsp with rfl
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv1.1.2.2.1; simp [readField?] at this
    refine ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib', .ptr dw.stBid 0, bufPtr, storedLen, last,
        .ptr sb soff, dw, pend, bv, pend', harg, rfl, hinv0, deflateStateInv_congr_all hblks hinv1,
        hp0, hbv0, (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hp1, hpeq,
        (readIntField?_congr_block prog.tags (hblks dw.stBid)).trans hbv1, h4le,
        fun fld hnf => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hun fld hnf),
        FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hnb hblks hspost,
        NoHeapLeak.congr_blocks_right hblks hnhl⟩,
      dw2, hhd2, localEffect_of_mem_ext heff hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨hlib, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw, pend, bv, pbsz,
       rfl, hlast, rfl, rfl, hinv, hsb, hpo0, hsn0, hpend, hbv, hpbsz, hroom, hbuf⟩
    have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hinv.1.2.1.choose_spec.1)
    refine ⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, bufPtr, storedLen, last, .ptr sb soff, sb, soff,
      dw, pend, bv, pbsz, rfl, hlast, rfl, rfl, stackSlotExt_deflateStateInv h hslot hinv, hsb,
      (readField?_congr_block prog.tags hst_eq).trans hpo0,
      (readNatField?_congr_block prog.tags hst_eq).trans hsn0,
      (readNatField?_congr_block prog.tags hst_eq).trans hpend,
      (readNatField?_congr_block prog.tags hst_eq).trans hbv,
      (readNatField?_congr_block prog.tags hst_eq).trans hpbsz, hroom, ?_⟩
    rcases hbuf with hz | ⟨hrd, hdisj⟩
    · exact Or.inl hz
    · rcases hrd with ⟨bb, bo, bblk, hbp, hbb, hin, hby⟩
      have hbb_eq := hslot.agree bb (hslot.not_mem_of_some hbb)
      exact Or.inr ⟨⟨bb, bo, bblk, hbp, hbb_eq.trans hbb, hin, hby⟩, hdisj⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk
      ⟨hlib_c, _, _, _, _, _, sb_c, soff_c, dw_c, _, _, _, harg_c, _, rfl, rfl, hinv_c, _⟩
      ⟨⟨hrv, hos, hlib_a, sPtr, bufPtr, storedLen, last, strmPtr, dw, pend, bv, pend', harg, hsp,
        hinv_m, hinv_a, hp_m, hbv_m, hp_a, hpeq, hbv_a, h4le, hun, hfp, hspost, hnhl⟩, _, _, heff⟩
    rcases hsp with rfl
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.2.1; ⟨b0, hb0, hk0⟩)
    have hst_c := hslot.agree dw.stBid hst_not
    have hst_d := dropBlks_blocks_not_mem m_after bs hst_not
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv_m.1.2.2.1; simp [readField?] at this
    have hsb_not : sb ∉ bs := by
      have hst_eq_c : dw.stBid = dw_c.stBid := by
        rw [harg_c] at harg; injection harg with hp; exact ((Val.ptr.inj hp).1).symm
      have hstrm_eq : (.ptr sb soff : Val) = .ptr sb_c soff_c := by
        have h1 := hinv_m.1.2.2.2.2.2.2.2.1
        rw [hst_eq_c, readField?_congr_block prog.tags (hslot.agree dw_c.stBid (hslot.not_mem_of_some hinv_c.1.2.1.choose_spec.1))] at h1
        exact Option.some.inj (h1.symm.trans hinv_c.1.2.2.2.2.2.2.2.1)
      injection hstrm_eq with hsb_eq _; subst hsb_eq
      exact hslot.not_mem_of_some (Option.isSome_iff_exists.mp (DeflateStateInvCore.strm_blk_some h hinv_c.1)).choose_spec
    have hinv_c' := stackSlotExt_deflateStateInv_back hslot hsb_not hinv_m
    have hinv_d := stackSlotExt_drop_deflateStateInv hslot hstk hsb_not hinv_a
    have hlib_d := hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a)
    have heff_d := (localEffect_tighten_of_framePreserved heff hfp).post_drop hslot (fun _ _ h => h)
    exact ⟨⟨hrv, hos, hos ▸ hlib_d, .ptr dw.stBid 0, bufPtr, storedLen, last, .ptr sb soff, dw,
        pend, bv, pend', harg, rfl, hinv_c', hinv_d,
        (readNatField?_congr_block prog.tags hst_c.symm).trans hp_m,
        (readNatField?_congr_block prog.tags hst_c.symm).trans hbv_m,
        (readNatField?_congr_block prog.tags hst_d).trans hp_a, hpeq,
        (readIntField?_congr_block prog.tags hst_d).trans hbv_a, h4le,
        fun fld hnf => (readField?_congr_block prog.tags hst_d).trans ((hun fld hnf).trans (readField?_congr_block prog.tags hst_c)),
        FramePreserved.dropBlks_step hslot hfp, StackPostPreserved.dropBlks_step hslot hspost,
        hslot.drop_noHeapLeak hnhl⟩,
      dw, by rw [harg]; rfl, heff_d⟩

end Zlib.Proof.TreesCore
