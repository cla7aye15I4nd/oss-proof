import Zlib.Code.«deflate.c»
import Zlib.Proof.Core.SymHeapBridge
import C99.Proof.VCGen.LibcSpecs

/-!
# Shared Primed Deflate Invariants, Specs, Schema Bridges, and Hash-Chain Lemmas (`Zlib.Proof.DeflateWinBase`)

Provides:
1. Primed aliases (`abbrev`) for the frozen Deflate state invariants (`DeflateAllocInv'`,
   `DeflateLmInitReady'`, `DeflateStateInvCore'`, `DeflateWindowInv'`, `DeflateMatchInv'`,
   `DeflateStateInv'`, defined in `Zlib.Proof.Invariant`) and for the frozen `FrozenCallSpec`
   pre/post predicates of `deflateStateCheck`, `lm_init`, `read_buf`, `slide_hash`,
   `fill_window`, and `longest_match` (defined in `Zlib.Proof.FrozenSpecs`).
2. `StructSchemaComplete` certificates (`internalStateSchemaComplete_of_init`,
   `zStreamSchemaComplete_of_init`), typed field extractors, and `StackSlotExt` / `congr_blocks`
   framing lemmas.
3. Relational hash-chain lemmas for `ValidPrevChain` and `SlidOnceValid` across `CLEAR_HASH`,
   `slide_hash`, and single-position hash insertion.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

/-! ## 1. Primed Aliases of Frozen Deflate State Invariants & Call Specifications -/

/-- Allocated-buffers invariant with explicit 2-byte base-address alignment on `prev` and `head`. -/
abbrev DeflateAllocInv' := @DeflateAllocInv

/-- Pre-`lm_init` state over `DeflateAllocInv'`. -/
abbrev DeflateLmInitReady' := @DeflateLmInitReady

/-- Core memory invariant for an initialized `deflate` stream (`0 ≤ strstart - blockStart ≤ 2^30`,
2-byte base alignment on `prev`/`head`, `hv < 2 * wsize`, and `SlidOnceValid` on `level = 0 ∧ matches = 1`). -/
abbrev DeflateStateInvCore' := @DeflateStateInvCore

/-- Status, header, lazy-match, and `insert` invariants shared by `fill_window` and `longest_match`. -/
abbrev DeflateBaseRestExtra' := @DeflateBaseRestExtra

/-- Strict `hv + insert < strstart` bound on `head` between `INSERT_STRING` steps. -/
abbrev DeflateStrictHeadExtra' := @DeflateStrictHeadExtra

/-- Idle `lookahead = 0` invariant for `level = 0` and fresh-reset (`last_flush = -2`) boundaries. -/
abbrev DeflateIdleLookExtra' := @DeflateIdleLookExtra

abbrev DeflateStateRestExtra' := @DeflateStateRestExtra

abbrev DeflateStateInv' := @DeflateStateInv

abbrev DeflateWindowInv' := @DeflateWindowInv

abbrev DeflateMatchInv' := @DeflateMatchInv

abbrev DeflateStateCheckPre' := @DeflateStateCheckPre

abbrev DeflateStateCheckPost' := DeflateStateCheckPost

abbrev LmInitPre' := @LmInitPre

abbrev LmInitPost' := @LmInitPost

abbrev FrozenLmInitPost' := @FrozenLmInitPost

abbrev ReadBufPre' := @ReadBufPre

abbrev ReadBufPost' := @ReadBufPost

abbrev FrozenReadBufPost' := @FrozenReadBufPost

abbrev SlideHashPre' := @SlideHashPre

abbrev SlideHashPost' := @SlideHashPost

abbrev FrozenSlideHashPost' := @FrozenSlideHashPost

abbrev FillWindowPre' := @FillWindowPre

abbrev FillWindowPost' := @FillWindowPostBase

abbrev FrozenFillWindowPost' := @FrozenFillWindowPostBase

abbrev LongestMatchPre' := @LongestMatchPre

abbrev LongestMatchPost' := @LongestMatchPost

abbrev FrozenLongestMatchPost' := @FrozenLongestMatchPost

/-! ## 2. Schema Completeness, Typed Field Extractors, and Framing Bridges -/

section SchemaCompleteness

open Lean Meta Elab Tactic in
local elab "unfold_lhs_eq" h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, rhs) := decl.type.eq? | throwError "expected equality at {h}"
  let some lhs' ← unfoldDefinition? lhs | throwError "cannot unfold head of {lhs}"
  let newType ← mkEq lhs' rhs
  let goal ← getMainGoal
  let prf := mkFVar decl.fvarId
  let newGoal ← goal.assert decl.userName newType prf
  let (_, newGoal) ← newGoal.intro1P
  let newGoal ← newGoal.tryClear decl.fvarId
  replaceMainGoal [newGoal]

theorem zStreamSchemaComplete :
    StructSchemaComplete (progOfTUs Zlib.allFiles).tags zStreamSchema := by
  intro fld foff fty hfl
  by_cases hmem_nm : fld ∈ zStreamSchema.fields.map (·.name)
  · rcases List.mem_map.mp hmem_nm with ⟨fd, hmem, rfl⟩
    have hfl' := zStreamLayoutOK.fieldLayoutSome fd hmem
    rw [hfl'] at hfl
    injection hfl with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact ⟨fd, hmem, rfl, rfl, rfl⟩
  · dsimp only [zStreamSchema] at hmem_nm hfl
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem_nm
    rcases hmem_nm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    unfold fieldLayout? at hfl
    rw [show (CTy.structTy "z_stream_s").unqual = .structTy "z_stream_s" from rfl] at hfl
    dsimp only at hfl
    rw [prog_tags_lookup_z_stream_s] at hfl
    dsimp only at hfl
    unfold_lhs_eq hfl; rw [show ("next_in" == fld) = false from beq_false_of_ne (Ne.symm h1), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("avail_in" == fld) = false from beq_false_of_ne (Ne.symm h2), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("total_in" == fld) = false from beq_false_of_ne (Ne.symm h3), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("next_out" == fld) = false from beq_false_of_ne (Ne.symm h4), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("avail_out" == fld) = false from beq_false_of_ne (Ne.symm h5), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("total_out" == fld) = false from beq_false_of_ne (Ne.symm h6), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("msg" == fld) = false from beq_false_of_ne (Ne.symm h7), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("state" == fld) = false from beq_false_of_ne (Ne.symm h8), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("zalloc" == fld) = false from beq_false_of_ne (Ne.symm h9), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("zfree" == fld) = false from beq_false_of_ne (Ne.symm h10), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("opaque" == fld) = false from beq_false_of_ne (Ne.symm h11), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("data_type" == fld) = false from beq_false_of_ne (Ne.symm h12), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("adler" == fld) = false from beq_false_of_ne (Ne.symm h13), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl; rw [show ("reserved" == fld) = false from beq_false_of_ne (Ne.symm h14), ite_eq_right Bool.false_ne_true] at hfl
    unfold_lhs_eq hfl
    cases hfl

end SchemaCompleteness

theorem zStreamSchemaComplete_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    StructSchemaComplete prog.tags zStreamSchema :=
  h.base.prog_tags_eq ▸ zStreamSchemaComplete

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

macro "deflate_schema_field_tac" : tactic => `(tactic|
  (try dsimp only [internalStateSchema, zStreamSchema, configSchema]
   vc_schema_field_tac))

theorem typedCell_to_structAt_zStream {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s")) :
    StructAt prog.tags m sb soff zStreamSchema true FieldVals.empty :=
  TypedCell.to_structAt_empty (zStreamLayoutOK_of_init h) htc

theorem DeflateStateCheckReady.to_structAt_empty {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {strmPtr : Val} {stBid : BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hscr : DeflateStateCheckReady prog.tags m strmPtr stBid) :
    StructAt prog.tags m stBid 0 internalStateSchema true FieldVals.empty := by
  have hok := internalStateLayoutOK_of_init h
  have hrf_strm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some strmPtr :=
    hscr.2.2.2.2.1
  unfold readField? at hrf_strm
  rw [h.base.prog_tags_eq, fieldLayout_internal_state_strm, ← h.base.prog_tags_eq] at hrf_strm
  simp only [Int.ofNat_zero, bind, Option.bind] at hrf_strm
  have hrd_ptr : Sem.readVal prog.tags m stBid 0
      (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))) = some strmPtr := by
    simpa [Sem.readVal, CTy.unqual] using hrf_strm
  exact HeapRwBlock.to_structAt_of_aligned hok hscr.2.2.2.1
    (fun blk hb => isAligned_8_of_readVal_ptr hb hrd_ptr)

theorem DeflateStateInvCore'.toStateCheckReady {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {dw : DeflateWitness} (h : DeflateStateInvCore' tags gEnv m strmPtr dw) :
    DeflateStateCheckReady tags m strmPtr dw.stBid :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem DeflateStateInvCore.to_structAt_empty {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {strmPtr : Val} {dw : DeflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCore' prog.tags gEnv m strmPtr dw) :
    StructAt prog.tags m dw.stBid 0 internalStateSchema true FieldVals.empty :=
  hinv.toStateCheckReady.to_structAt_empty h

theorem DeflateStateInv'.toWindowInv' {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {dw : DeflateWitness} (h : DeflateStateInv' tags gEnv m strmPtr dw) :
    DeflateWindowInv' tags gEnv m strmPtr dw :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem DeflateStateInv'.toMatchInv' {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {dw : DeflateWitness} (h : DeflateStateInv' tags gEnv m strmPtr dw) :
    DeflateMatchInv' tags gEnv m strmPtr dw :=
  ⟨h.1, h.2.1, h.2.2.2⟩

private theorem readVal_int_inv_unqual_dw {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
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
    rw [hb] at hrd; dsimp only [bind, Option.bind] at hrd
    cases hal : Mem.isAligned blk off ik.align with
    | false => rw [hal] at hrd; simp [guard] at hrd
    | true =>
      rw [hal] at hrd; simp only [guard_true] at hrd
      cases hrb : m.readBytes b off ik.bytes with
      | none => rw [hrb] at hrd; cases hrd
      | some bs =>
        rw [hrb] at hrd; dsimp only [bind, Option.bind] at hrd
        cases hdec : Mem.decodeInt ik bs with
        | none => rw [hdec] at hrd; cases hrd
        | some bv =>
          rw [hdec] at hrd; simp only [pure, Pure.pure, Option.some.injEq] at hrd
          exact ⟨bv, hrd.symm⟩

theorem readVal_u16_of_readNatField?_dw {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd) (hfty : fd.ty.unqual = .int .u16)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 16 ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty =
        some (.int .u16 (BitVec.ofNat IntKind.u16.bits n)) := by
  unfold readNatField? at hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hrn
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    obtain ⟨bv, rfl⟩ := readVal_int_inv_unqual_dw hfty hrd
    simp only [hrf, bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte,
      Option.some.injEq] at hrn
    subst hrn
    exact ⟨by simpa [IntKind.bits] using bv.isLt, by simpa using hrd⟩

theorem readVal_u64_of_readNatField?_dw {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd) (hfty : fd.ty.unqual = .int .u64)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 64 ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits n)) := by
  unfold readNatField? at hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hrn
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    obtain ⟨bv, rfl⟩ := readVal_int_inv_unqual_dw hfty hrd
    simp only [hrf, bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte,
      Option.some.injEq] at hrn
    subst hrn
    exact ⟨by simpa [IntKind.bits] using bv.isLt, by simpa using hrd⟩

theorem readVal_u8_of_readNatField?_dw {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd) (hfty : fd.ty.unqual = .int .u8)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 8 ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty =
        some (.int .u8 (BitVec.ofNat IntKind.u8.bits n)) := by
  unfold readNatField? at hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hrn
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    obtain ⟨bv, rfl⟩ := readVal_int_inv_unqual_dw hfty hrd
    simp only [hrf, bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte,
      Option.some.injEq] at hrn
    subst hrn
    exact ⟨by simpa [IntKind.bits] using bv.isLt, by simpa using hrd⟩

theorem readVal_i64_of_readIntField?_dw {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd) (hfty : fd.ty.unqual = .int .i64)
    (hri : readIntField? tags m (.ptr b off) stTag fld = some z) :
    -2 ^ 63 ≤ z ∧ z < 2 ^ 63 ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty =
        some (.int .i64 (BitVec.ofInt IntKind.i64.bits z)) := by
  unfold readIntField? at hri
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hri
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    obtain ⟨bv, rfl⟩ := readVal_int_inv_unqual_dw hfty hrd
    simp only [hrf, bind, Option.bind, Option.some.injEq] at hri
    subst hri
    exact ⟨by simpa [IntKind.bits] using BitVec.le_toInt (x := bv),
           by simpa [IntKind.bits] using BitVec.toInt_lt (x := bv),
           by simpa using hrd⟩

theorem _root_.C99.Proof.VCGen.StructAt.readNatField?_u16_dw
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {stTag fld : String} {fd : FieldDesc} {bv : BitVec IntKind.u16.bits} {n : Nat}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy stTag := by rfl)
    (hf : schema.field? fld = some fd := by deflate_schema_field_tac)
    (hv : vals fld = some (.int .u16 bv) := by vc_field_vals_tac)
    (hn : bv.toNat = n := by zlib_bv_val_tac) :
    readNatField? tags m (.ptr b off) stTag fld = some n := by
  subst hn; unfold readNatField?; rw [hs.readField?_eq hty hf hv]; rfl

theorem _root_.C99.Proof.VCGen.StructAt.readIntField?_i64_dw
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {stTag fld : String} {fd : FieldDesc} {bv : BitVec IntKind.i64.bits} {z : Int}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy stTag := by rfl)
    (hf : schema.field? fld = some fd := by deflate_schema_field_tac)
    (hv : vals fld = some (.int .i64 bv) := by vc_field_vals_tac)
    (hz : bv.toInt = z := by zlib_bv_val_tac) :
    readIntField? tags m (.ptr b off) stTag fld = some z := by
  subst hz; unfold readIntField?; rw [hs.readField?_eq hty hf hv]; rfl

theorem libGlobals_ro_block_eq_dw {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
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

theorem zlibExt_memcpy_iff_dw (userExt : ExtHandler) :
    ∀ args m os out, zlibExt userExt "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out := by
  intro args m os out; dsimp [zlibExt]
  have h2 : isStdLibcSym "memcpy" = true := by decide
  simp [h2]

theorem zlibExt_memset_iff_dw (userExt : ExtHandler) :
    ∀ args m os out, zlibExt userExt "memset" args m os out ↔ Libc.ExtStep "memset" args m os out := by
  intro args m os out; dsimp [zlibExt]
  have h2 : isStdLibcSym "memset" = true := by decide
  simp [h2]

/-! ## 3. Block-Congruence & `StackSlotExt` Lemmas for Primed Invariants -/

theorem DeflateStreamNullAbort.congr_block {tags : TypeEnv} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    (heq : m2.blocks sb = m1.blocks sb)
    (h : DeflateStreamNullAbort tags m1 (.ptr sb soff)) :
    DeflateStreamNullAbort tags m2 (.ptr sb soff) := by
  unfold DeflateStreamNullAbort at h ⊢
  simp only [readField?_congr_block tags heq]
  exact h

theorem DeflateStateCheckReady.congr_blocks {tags : TypeEnv} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {stBid : BlockId}
    (hsb : m2.blocks sb = m1.blocks sb) (hst : m2.blocks stBid = m1.blocks stBid)
    (h : DeflateStateCheckReady tags m1 (.ptr sb soff) stBid) :
    DeflateStateCheckReady tags m2 (.ptr sb soff) stBid := by
  rcases h with ⟨h1, h2, h3, hh, h4, status, h5, hmem⟩
  exact ⟨(readField?_congr_block tags hsb).trans h1,
    (readField?_congr_block tags hsb).trans h2,
    (readField?_congr_block tags hsb).trans h3,
    hh.congr_blocks hst,
    (readField?_congr_block tags hst).trans h4,
    status, (readIntField?_congr_block tags hst).trans h5, hmem⟩

theorem DeflateAllocInv.owned_heap {tags : TypeEnv} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (h : DeflateAllocInv' tags m strmPtr dw) :
    ∀ x ∈ dw.ownedList, ∃ blk, m.blocks x = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw := by
  rcases h with ⟨_, ⟨_, _, _, ⟨stblk, hst, hstk, hstp, _⟩, _⟩, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨wblk, hw, hwk, hwp, _⟩, _,
      ⟨pblk, hp, hpk, hpp, _⟩, _, _,
      ⟨_, _, _, _, _, hblk, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, hhk, hhp, _⟩, _⟩,
    ⟨_, _, _, _, pbufblk, _, _, _, _, _, _, _, _, _, _, hpb, hpbk, hpbp, _⟩, _⟩
  intro x hx
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨stblk, hst, hstk, hstp⟩
  · exact ⟨wblk, hw, hwk, hwp⟩
  · exact ⟨pblk, hp, hpk, hpp⟩
  · exact ⟨hblk, hh, hhk, hhp⟩
  · exact ⟨pbufblk, hpb, hpbk, hpbp⟩

theorem DeflateStateInvCore'.owned_heap {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {dw : DeflateWitness}
    (h : DeflateStateInvCore' tags gEnv m strmPtr dw) :
    ∀ x ∈ dw.ownedList, ∃ blk, m.blocks x = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw := by
  rcases h with ⟨_, ⟨stblk, hst, hstk, hstp, _⟩, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨wblk, hw, hwk, hwp, _⟩, _,
      ⟨pblk, hp, hpk, hpp, _⟩, _, _,
      ⟨_, _, _, _, _, hblk, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, hhk, hhp, _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, pbufblk, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hpb, hpbk, hpbp, _⟩, _⟩
  intro x hx
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨stblk, hst, hstk, hstp⟩
  · exact ⟨wblk, hw, hwk, hwp⟩
  · exact ⟨pblk, hp, hpk, hpp⟩
  · exact ⟨hblk, hh, hhk, hhp⟩
  · exact ⟨pbufblk, hpb, hpbk, hpbp⟩

theorem DeflateAllocInv.congr_blocks {tags : TypeEnv} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hsb : m2.blocks sb = m1.blocks sb)
    (hown : ∀ b ∈ dw.ownedList, m2.blocks b = m1.blocks b)
    (h : DeflateAllocInv' tags m1 (.ptr sb soff) dw) :
    DeflateAllocInv' tags m2 (.ptr sb soff) dw := by
  have hst := hown dw.stBid (by simp [DeflateWitness.ownedList])
  have hwin := hown dw.winBid (by simp [DeflateWitness.ownedList])
  have hprv := hown dw.prevBid (by simp [DeflateWitness.ownedList])
  have hhd := hown dw.headBid (by simp [DeflateWitness.ownedList])
  have hpbf := hown dw.pbufBid (by simp [DeflateWitness.ownedList])
  rcases h with ⟨hnd, hscr, hop, hwrap, hgz, hsc, hw, hp, htr, hlt, hdt, hblt, hblc, hdep⟩
  refine ⟨hnd, hscr.congr_blocks hsb hst,
    by simpa [readField?_congr_block tags hsb] using hop,
    by simpa [readIntField?_congr_block tags hst] using hwrap,
    by simpa [readField?_congr_block tags hst] using hgz,
    by simpa [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] using hsc,
    ?_, ?_,
    by simpa [readVal_eq_of_blocks_eq tags hst, readIntField?_congr_block tags hst] using htr,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hlt i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hdt i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hblt i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hblc i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hdep i hi⟩
  · rcases hw with ⟨wb, ws, wm, wz, r1, r2, r3, r4, b1, b2, b3, b4, b5,
      r5, hwb, r6, hpb, hpba, hpnp, hhash, hpos⟩
    refine ⟨wb, ws, wm, wz,
      (readNatField?_congr_block tags hst).trans r1,
      (readNatField?_congr_block tags hst).trans r2,
      (readNatField?_congr_block tags hst).trans r3,
      (readNatField?_congr_block tags hst).trans r4,
      b1, b2, b3, b4, b5,
      (readField?_congr_block tags hst).trans r5, hwb.congr_blocks hwin,
      (readField?_congr_block tags hst).trans r6, hpb.congr_blocks hprv,
      fun blk hb => hpba blk (hprv ▸ hb), hpnp.congr_block hprv, ?_, ?_⟩
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
        f6, hmb, rest⟩
      exact ⟨ih, hb, hs, hm, hsh, hblk,
        (readNatField?_congr_block tags hst).trans f1,
        (readNatField?_congr_block tags hst).trans f2,
        (readNatField?_congr_block tags hst).trans f3,
        (readNatField?_congr_block tags hst).trans f4,
        (readNatField?_congr_block tags hst).trans f5,
        g1, g2, g3, g4, g5, g6, g7,
        (readField?_congr_block tags hst).trans f6, hhd ▸ hmb, rest⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, hmwb, hbytes⟩
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk,
        (readIntField?_congr_block tags hst).trans q1,
        (readNatField?_congr_block tags hst).trans q2,
        (readNatField?_congr_block tags hst).trans q3,
        (readIntField?_congr_block tags hst).trans q4,
        (readNatField?_congr_block tags hst).trans q5,
        (readNatField?_congr_block tags hst).trans q6,
        (readNatField?_congr_block tags hst).trans q7,
        (readNatField?_congr_block tags hst).trans q8,
        (readNatField?_congr_block tags hst).trans q9,
        (readNatField?_congr_block tags hst).trans q10,
        (readNatField?_congr_block tags hst).trans q11,
        (readIntField?_congr_block tags hst).trans q12,
        (readNatField?_congr_block tags hst).trans q13,
        (readIntField?_congr_block tags hst).trans q14,
        (readNatField?_congr_block tags hst).trans q15,
        c1, c2, c3, c4, c5, hwin ▸ hmwb, hbytes⟩
  · rcases hp with ⟨lb, pbs, se, mt, pblk, r1, r2, r3, r4, r5, r6, k1, k2, k3, k4, hmpb, rest⟩
    exact ⟨lb, pbs, se, mt, pblk,
      (readNatField?_congr_block tags hst).trans r1,
      (readNatField?_congr_block tags hst).trans r2,
      (readField?_congr_block tags hst).trans r3,
      (readField?_congr_block tags hst).trans r4,
      (readNatField?_congr_block tags hst).trans r5,
      (readNatField?_congr_block tags hst).trans r6,
      k1, k2, k3, k4, hpbf ▸ hmpb, rest⟩

theorem DeflateLmInitReady.congr_blocks {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hsb : m2.blocks sb = m1.blocks sb)
    (hown : ∀ b ∈ dw.ownedList, m2.blocks b = m1.blocks b)
    (h : DeflateLmInitReady' tags gEnv m1 (.ptr sb soff) dw) :
    DeflateLmInitReady' tags gEnv m2 (.ptr sb soff) dw := by
  have hst := hown dw.stBid (by simp [DeflateWitness.ownedList])
  have hpbf := hown dw.pbufBid (by simp [DeflateWitness.ownedList])
  rcases h with ⟨hal, had, hgz, hbv, hwr, hpbuf, hdesc, hsym⟩
  refine ⟨hal.congr_blocks hsb hown,
    by simpa [readNatField?_congr_block tags hsb] using had,
    fun hn st hstf => hgz ((readField?_congr_block tags hst).symm.trans hn) st
      ((readIntField?_congr_block tags hst).symm.trans hstf),
    fun st bv h1 h2 => hbv st bv ((readIntField?_congr_block tags hst).symm.trans h1)
      ((readIntField?_congr_block tags hst).symm.trans h2),
    fun w h1 h2 => (readIntField?_congr_block tags hst).trans
      (hwr w ((readIntField?_congr_block tags hst).symm.trans h1) h2),
    ?_,
    by simpa [readVal_eq_of_blocks_eq tags hst] using hdesc,
    hsym.congr_blocks hst hpbf⟩
  rcases hpbuf with ⟨lb, pbs, poo, pend, sn, se, ol, sl, bb, bv, bu, pblk,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13,
    c1, c2, c3, c4, c5, c6, c7, c8, hmpb, rest⟩
  exact ⟨lb, pbs, poo, pend, sn, se, ol, sl, bb, bv, bu, pblk,
    (readNatField?_congr_block tags hst).trans r1,
    (readNatField?_congr_block tags hst).trans r2,
    (readField?_congr_block tags hst).trans r3,
    (readField?_congr_block tags hst).trans r4,
    (readNatField?_congr_block tags hst).trans r5,
    (readField?_congr_block tags hst).trans r6,
    (readNatField?_congr_block tags hst).trans r7,
    (readNatField?_congr_block tags hst).trans r8,
    (readNatField?_congr_block tags hst).trans r9,
    (readNatField?_congr_block tags hst).trans r10,
    (readNatField?_congr_block tags hst).trans r11,
    (readIntField?_congr_block tags hst).trans r12,
    (readIntField?_congr_block tags hst).trans r13,
    c1, c2, c3, c4, c5, c6, c7, c8, hpbf ▸ hmpb, rest⟩

theorem DeflateStateInvCore'.congr_blocks {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {strmPtr : Val} {dw : DeflateWitness}
    (hown : ∀ b ∈ dw.ownedList, m2.blocks b = m1.blocks b)
    (hstrm :
      readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
      readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
      readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
      readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque" ∧
      readNatField? tags m2 strmPtr "z_stream_s" "adler" = readNatField? tags m1 strmPtr "z_stream_s" "adler")
    (h : DeflateStateInvCore' tags gEnv m1 strmPtr dw) :
    DeflateStateInvCore' tags gEnv m2 strmPtr dw := by
  have hst := hown dw.stBid (by simp [DeflateWitness.ownedList])
  have hwin := hown dw.winBid (by simp [DeflateWitness.ownedList])
  have hprv := hown dw.prevBid (by simp [DeflateWitness.ownedList])
  have hhd := hown dw.headBid (by simp [DeflateWitness.ownedList])
  have hpbf := hown dw.pbufBid (by simp [DeflateWitness.ownedList])
  rcases h with ⟨hnd, hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, hsym⟩
  refine ⟨hnd, hhst.congr_blocks hst,
    hstrm.1.trans hs1, hstrm.2.1.trans hs2, hstrm.2.2.1.trans hs3,
    by simpa [hstrm.2.2.2.1] using hop,
    by simpa [hstrm.2.2.2.2] using had,
    (readField?_congr_block tags hst).trans hstrm_f,
    by simpa [readIntField?_congr_block tags hst] using hstat,
    by simpa [readIntField?_congr_block tags hst] using hwrap,
    by simpa [readField?_congr_block tags hst] using hgz,
    by simpa [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] using hsc,
    ?_, ?_,
    by simpa [readVal_eq_of_blocks_eq tags hst] using hdesc,
    by simpa [readVal_eq_of_blocks_eq tags hst, readIntField?_congr_block tags hst] using htr,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hlt i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hdt i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hblt i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hblc i hi,
    fun i hi => by simpa [readVal_eq_of_blocks_eq tags hst] using hdep i hi,
    ?_, hsym.congr_blocks hst hpbf⟩
  · rcases hw with ⟨wb, ws, wm, wz, r1, r2, r3, r4, b1, b2, b3, b4, b5,
      r5, hwb, r6, hpb, hpba, hpnp, hhash, hpos⟩
    refine ⟨wb, ws, wm, wz,
      (readNatField?_congr_block tags hst).trans r1,
      (readNatField?_congr_block tags hst).trans r2,
      (readNatField?_congr_block tags hst).trans r3,
      (readNatField?_congr_block tags hst).trans r4,
      b1, b2, b3, b4, b5,
      (readField?_congr_block tags hst).trans r5, hwb.congr_blocks hwin,
      (readField?_congr_block tags hst).trans r6, hpb.congr_blocks hprv,
      fun blk hb => hpba blk (hprv ▸ hb), hpnp.congr_block hprv, ?_, ?_⟩
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
        f6, hmb, k1, k2, k3, k4, k5, hrd⟩
      exact ⟨ih, hb, hs, hm, hsh, hblk,
        (readNatField?_congr_block tags hst).trans f1,
        (readNatField?_congr_block tags hst).trans f2,
        (readNatField?_congr_block tags hst).trans f3,
        (readNatField?_congr_block tags hst).trans f4,
        (readNatField?_congr_block tags hst).trans f5,
        g1, g2, g3, g4, g5, g6, g7,
        (readField?_congr_block tags hst).trans f6, hhd ▸ hmb, k1, k2, k3, k4, k5,
        fun i hi => by simpa [readVal_eq_of_blocks_eq tags hhd] using hrd i hi⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb, hbytes⟩
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk,
        (readIntField?_congr_block tags hst).trans q1,
        (readNatField?_congr_block tags hst).trans q2,
        (readNatField?_congr_block tags hst).trans q3,
        (readIntField?_congr_block tags hst).trans q4,
        (readNatField?_congr_block tags hst).trans q5,
        (readNatField?_congr_block tags hst).trans q6,
        (readNatField?_congr_block tags hst).trans q7,
        (readNatField?_congr_block tags hst).trans q8,
        (readNatField?_congr_block tags hst).trans q9,
        (readNatField?_congr_block tags hst).trans q10,
        (readNatField?_congr_block tags hst).trans q11,
        (readIntField?_congr_block tags hst).trans q12,
        (readNatField?_congr_block tags hst).trans q13,
        (readIntField?_congr_block tags hst).trans q14,
        (readNatField?_congr_block tags hst).trans q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwin ▸ hmwb, hbytes⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, rest⟩
    exact ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      (readNatField?_congr_block tags hst).trans r1,
      (readNatField?_congr_block tags hst).trans r2,
      (readField?_congr_block tags hst).trans r3,
      (readField?_congr_block tags hst).trans r4,
      (readNatField?_congr_block tags hst).trans r5,
      (readField?_congr_block tags hst).trans r6,
      (readNatField?_congr_block tags hst).trans r7,
      (readNatField?_congr_block tags hst).trans r8,
      (readNatField?_congr_block tags hst).trans r9,
      (readNatField?_congr_block tags hst).trans r10,
      (readNatField?_congr_block tags hst).trans r11,
      (readNatField?_congr_block tags hst).trans r12,
      (readIntField?_congr_block tags hst).trans r13,
      (readIntField?_congr_block tags hst).trans r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hpbf ▸ hmpb, rest⟩
  · intro lv mt ws hs ss ins f1 f2 f4 f5 f6 f7
    simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] at f1 f2 f4 f5 f6 f7
    obtain ⟨c2, c3⟩ := hchain lv mt ws hs ss ins f1 f2 f4 f5 f6 f7
    exact ⟨fun ho => (c2 ho).congr_blocks hhd hprv, fun ha => (c3 ha).congr_blocks hhd hprv⟩

theorem DeflateBaseRestExtra'.congr_block {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (h : DeflateBaseRestExtra' tags m1 dw) :
    DeflateBaseRestExtra' tags m2 dw := by
  rcases h with ⟨hbi, hgz, hmatch⟩
  refine ⟨?_, ?_, ?_⟩
  · intro st bv h1 h2; rw [readIntField?_congr_block tags hst] at h1 h2; exact hbi st bv h1 h2
  · intro hn st h1; rw [readField?_congr_block tags hst] at hn; rw [readIntField?_congr_block tags hst] at h1; exact hgz hn st h1
  · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] at f1 f2 f3 f4 f5 f6 f7 f8 f9
    exact hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9

theorem DeflateStrictHeadExtra'.congr_blocks {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (h : DeflateStrictHeadExtra' tags m1 dw) :
    DeflateStrictHeadExtra' tags m2 dw :=
  ⟨DeflateStrictHeadCore.congr_blocks hst hhd hprv h.1, DeflateHeadHorizon.congr_blocks hst hhd h.2⟩

theorem DeflateIdleLookExtra'.congr_block {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (h : DeflateIdleLookExtra' tags m1 dw) :
    DeflateIdleLookExtra' tags m2 dw := by
  intro lk lv lf bs ss f1 f2 f3 f4 f5
  simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] at f1 f2 f3 f4 f5
  exact h lk lv lf bs ss f1 f2 f3 f4 f5

theorem DeflateWindowInv.congr_blocks {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hsb : m2.blocks sb = m1.blocks sb)
    (hown : ∀ b ∈ dw.ownedList, m2.blocks b = m1.blocks b)
    (h : DeflateWindowInv' tags gEnv m1 (.ptr sb soff) dw) :
    DeflateWindowInv' tags gEnv m2 (.ptr sb soff) dw := by
  have hst := hown dw.stBid (by simp [DeflateWitness.ownedList])
  have hhd := hown dw.headBid (by simp [DeflateWitness.ownedList])
  have hprv := hown dw.prevBid (by simp [DeflateWitness.ownedList])
  exact ⟨DeflateStateInvCore'.congr_blocks hown ⟨readField?_congr_block tags hsb, readField?_congr_block tags hsb,
      readField?_congr_block tags hsb, readField?_congr_block tags hsb,
      readNatField?_congr_block tags hsb⟩ h.1,
    h.2.1.congr_block hst, h.2.2.congr_blocks hst hhd hprv⟩

theorem DeflateMatchInv.congr_blocks {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {strmPtr : Val} {dw : DeflateWitness}
    (hown : ∀ b ∈ dw.ownedList, m2.blocks b = m1.blocks b)
    (hstrm :
      readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
      readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
      readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
      readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque" ∧
      readNatField? tags m2 strmPtr "z_stream_s" "adler" = readNatField? tags m1 strmPtr "z_stream_s" "adler")
    (h : DeflateMatchInv' tags gEnv m1 strmPtr dw) :
    DeflateMatchInv' tags gEnv m2 strmPtr dw := by
  have hst := hown dw.stBid (by simp [DeflateWitness.ownedList])
  exact ⟨DeflateStateInvCore'.congr_blocks hown hstrm h.1, h.2.1.congr_block hst, h.2.2.congr_block hst⟩

theorem DeflateStateInv'.congr_blocks {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {strmPtr : Val} {dw : DeflateWitness}
    (hown : ∀ b ∈ dw.ownedList, m2.blocks b = m1.blocks b)
    (hstrm :
      readField? tags m2 strmPtr "z_stream_s" "state" = readField? tags m1 strmPtr "z_stream_s" "state" ∧
      readField? tags m2 strmPtr "z_stream_s" "zalloc" = readField? tags m1 strmPtr "z_stream_s" "zalloc" ∧
      readField? tags m2 strmPtr "z_stream_s" "zfree" = readField? tags m1 strmPtr "z_stream_s" "zfree" ∧
      readField? tags m2 strmPtr "z_stream_s" "opaque" = readField? tags m1 strmPtr "z_stream_s" "opaque" ∧
      readNatField? tags m2 strmPtr "z_stream_s" "adler" = readNatField? tags m1 strmPtr "z_stream_s" "adler")
    (h : DeflateStateInv' tags gEnv m1 strmPtr dw) :
    DeflateStateInv' tags gEnv m2 strmPtr dw := by
  have hst := hown dw.stBid (by simp [DeflateWitness.ownedList])
  have hhd := hown dw.headBid (by simp [DeflateWitness.ownedList])
  have hprv := hown dw.prevBid (by simp [DeflateWitness.ownedList])
  exact ⟨DeflateStateInvCore'.congr_blocks hown hstrm h.1,
    h.2.1.congr_block hst, h.2.2.1.congr_blocks hst hhd hprv, h.2.2.2.congr_block hst⟩

theorem strm_blk_some_of_state_field {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {stBid : BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hst_f : readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr stBid 0)) :
    ∃ sblk, m.blocks sb = some sblk := by
  cases hb : m.blocks sb with
  | some sblk => exact ⟨sblk, rfl⟩
  | none =>
    exfalso
    unfold readField? Sem.readVal Mem.readBytes at hst_f
    rw [h.base.prog_tags_eq, fieldLayout_z_stream_s_state] at hst_f
    simp [hb, CTy.unqual] at hst_f

theorem strmPtr_ptr_of_state_field {tags : TypeEnv} {m : Mem} {strmPtr : Val} {stBid : BlockId}
    (hst_f : readField? tags m strmPtr "z_stream_s" "state" = some (.ptr stBid 0)) :
    ∃ sb soff, strmPtr = .ptr sb soff := by
  cases strmPtr with
  | ptr sb soff => exact ⟨sb, soff, rfl⟩
  | _ => simp [readField?] at hst_f

theorem stackSlotExt_strm_eq {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem} {os0 : OSState}
    {strmPtr : Val} {stBid : BlockId} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hst_f : readField? prog.tags m_clean strmPtr "z_stream_s" "state" = some (.ptr stBid 0)) :
    readField? prog.tags m strmPtr "z_stream_s" "state" = readField? prog.tags m_clean strmPtr "z_stream_s" "state" ∧
    readField? prog.tags m strmPtr "z_stream_s" "zalloc" = readField? prog.tags m_clean strmPtr "z_stream_s" "zalloc" ∧
    readField? prog.tags m strmPtr "z_stream_s" "zfree" = readField? prog.tags m_clean strmPtr "z_stream_s" "zfree" ∧
    readField? prog.tags m strmPtr "z_stream_s" "opaque" = readField? prog.tags m_clean strmPtr "z_stream_s" "opaque" ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "adler" = readNatField? prog.tags m_clean strmPtr "z_stream_s" "adler" := by
  obtain ⟨sb, soff, rfl⟩ := strmPtr_ptr_of_state_field hst_f
  obtain ⟨sblk, hsblk⟩ := strm_blk_some_of_state_field h hst_f
  have heq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  exact ⟨readField?_congr_block prog.tags heq, readField?_congr_block prog.tags heq,
    readField?_congr_block prog.tags heq, readField?_congr_block prog.tags heq,
    readNatField?_congr_block prog.tags heq⟩

/-! ## 4. `u16` Alignment & Relational Hash-Chain Lemmas (`ValidPrevChain`, `SlidOnceValid`) -/

theorem isAligned_u16_of_baseEven {blk : Block} {k : Nat}
    (heven : blk.baseAddr.toNat % 2 = 0) (hk63 : 2 * k < 2 ^ 63) :
    Mem.isAligned blk (Int64.ofNat (2 * k)) 2 = true := by
  have heq : Int64.ofNat (2 * k) = Int64.ofInt ((2 * k : Nat) : Int) :=
    congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 (2 * k)).symm
  have hoff : (Int64.ofNat (2 * k)).toInt = ((2 * k : Nat) : Int) := by
    rw [heq]; exact int64_ofInt_toInt (by omega) (by omega)
  rw [isAligned_iff]
  refine ⟨by omega, by decide, ?_⟩
  rw [hoff, Int.toNat_natCast]
  omega

theorem nonPtrBytes_of_blockWrittenAt_bytes {m : Mem} {b : BlockId} {blk blk' : Block}
    {off : Int64} {bs : List UInt8} {len : Nat}
    (hb' : m.blocks b = some blk')
    (hnp : ∀ j < len, blk.bytes j = .undef ∨ ∃ u : UInt8, blk.bytes j = .byte u)
    (hw : BlockWrittenAt blk blk' off (bs.map MemByte.byte)) :
    NonPtrBytes m b len := by
  refine ⟨blk', hb', fun j hj => ?_⟩
  have hbw := hw.2 j
  split at hbw
  · rename_i hrange
    have hlt : j - off.toInt.toNat < bs.length := by rw [List.length_map] at hrange; omega
    rw [hbw, List.getElem?_map, List.getElem?_eq_getElem hlt]
    exact Or.inr ⟨bs[j - off.toInt.toNat], rfl⟩
  · rw [hbw]; exact hnp j hj

theorem validPrevChain_zero_of_all_zero {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize : Nat}
    (hhd : ∀ i < hsize,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) :
    ValidPrevChain tags m headBid prevBid hsize wsize 0 := by
  refine ⟨fun i hi => ⟨0#16, hhd i hi, by decide⟩, fun p hpr => ?_⟩
  exfalso
  induction hpr with
  | head hi hp0 hle _ _ => omega
  | step _ _ _ _ _ ih => exact ih

private theorem prevReachable_pos {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize bound p : Nat}
    (h : PrevReachable tags m headBid prevBid hsize wsize bound p) : 0 < p ∧ bound < p + wsize := by
  induction h with
  | head _ hp0 _ hhor _ => exact ⟨hp0, hhor⟩
  | step _ hp0 _ hhor _ _ => exact ⟨hp0, hhor⟩

private theorem prevReachable_lt_str {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart str ins p : Nat}
    (hvpc : ValidPrevChain tags m headBid prevBid hsize wsize strstart)
    (hhd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + ins < strstart))
    (hsum : str + ins = strstart)
    (hpr : PrevReachable tags m headBid prevBid hsize wsize strstart p) :
    p < str := by
  induction hpr with
  | @head i hv hi hp0 _ _ hrv =>
    obtain ⟨hv0, hrv0, hlt0⟩ := hhd i hi
    rw [hrv] at hrv0; injection hrv0 with heq; injection heq with _ hbveq; subst hbveq
    omega
  | step hq _ _ _ hrv ih =>
    obtain ⟨pv0, hrv0, hlt0⟩ := hvpc.2 _ hq
    rw [hrv] at hrv0; injection hrv0 with heq; injection heq with _ hbveq; subst hbveq
    omega

private theorem mod_ne_of_lt_diff_lt {p str wsize : Nat}
    (hlt : p < str) (hdiff : str < p + wsize) : p % wsize ≠ str % wsize := by
  intro heq
  have hwpos : 0 < wsize := by omega
  have hd1 := Nat.div_add_mod p wsize
  have hd2 := Nat.div_add_mod str wsize
  rw [heq] at hd1
  have hle_div : p / wsize + 1 ≤ str / wsize :=
    Classical.byContradiction fun hgt => by
      have heq_div : str / wsize ≤ p / wsize := by omega
      have hmul : wsize * (str / wsize) ≤ wsize * (p / wsize) := Nat.mul_le_mul_left wsize heq_div
      omega
  have hmul : wsize * (p / wsize + 1) ≤ wsize * (str / wsize) := Nat.mul_le_mul_left wsize hle_div
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

/-- Hash insertion `prev[str % wsize] = head[insH]; head[insH] = (Pos)str` at `str = strstart - ins`
(`1 ≤ ins`) preserves both `ValidPrevChain` and the strict `head` bound for `ins - 1`. -/
theorem validPrevChain_insert_step {tags : TypeEnv} {m m' : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart str ins insH : Nat} {oldHv : BitVec 16}
    (hinsH : insH < hsize) (hwpos : 0 < wsize)
    (hsum : str + ins = strstart) (hins1 : 1 ≤ ins) (hstr16 : str < 65536)
    (hold_rd : Sem.readVal tags m headBid (Int64.ofNat (2 * insH)) (.int .u16) = some (.int .u16 oldHv))
    (hnew_hd : Sem.readVal tags m' headBid (Int64.ofNat (2 * insH)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 str)))
    (hoth_hd : ∀ i < hsize, i ≠ insH →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16))
    (hnew_pv : Sem.readVal tags m' prevBid (Int64.ofNat (2 * (str % wsize))) (.int .u16) =
      some (.int .u16 oldHv))
    (hoth_pv : ∀ j < wsize, j ≠ str % wsize →
      Sem.readVal tags m' prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m prevBid (Int64.ofNat (2 * j)) (.int .u16))
    (hvpc : ValidPrevChain tags m headBid prevBid hsize wsize strstart)
    (hhd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + ins < strstart)) :
    ValidPrevChain tags m' headBid prevBid hsize wsize strstart ∧
    (∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + (ins - 1) < strstart)) := by
  have hstr_nat : (BitVec.ofNat 16 str).toNat = str := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstr16]
  have hold_bound : oldHv.toNat = 0 ∨ oldHv.toNat + ins < strstart := by
    obtain ⟨hv0, hrv0, hb0⟩ := hhd insH hinsH
    rw [hold_rd] at hrv0; injection hrv0 with h1; injection h1 with _ h2; subst h2; exact hb0
  have hhd' : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + (ins - 1) < strstart) := by
    intro i hi
    by_cases heq : i = insH
    · subst heq; exact ⟨BitVec.ofNat 16 str, hnew_hd, by rw [hstr_nat]; omega⟩
    · obtain ⟨hv, hrv, hb⟩ := hhd i hi
      exact ⟨hv, (hoth_hd i hi heq).trans hrv, by omega⟩
  have hreach_inv : ∀ p, PrevReachable tags m' headBid prevBid hsize wsize strstart p →
      PrevReachable tags m headBid prevBid hsize wsize strstart p ∨ p = str := by
    intro p hpr
    induction hpr with
    | @head i hv hi hp0 hle hhor hrv =>
      by_cases heq : i = insH
      · subst heq; rw [hnew_hd] at hrv
        injection hrv with h1; injection h1 with _ h2; subst h2
        exact Or.inr hstr_nat
      · rw [hoth_hd i hi heq] at hrv
        exact Or.inl (.head hi hp0 hle hhor hrv)
    | @step q pv hq hp0 hle hhor hrv ih =>
      rcases ih with hq_old | rfl
      · have hq_lt : q < str := prevReachable_lt_str hvpc hhd hsum hq_old
        have hq_hor : strstart < q + wsize := (prevReachable_pos hq_old).2
        have hmod_ne : q % wsize ≠ str % wsize := mod_ne_of_lt_diff_lt hq_lt (by omega)
        rw [hoth_pv (q % wsize) (Nat.mod_lt q hwpos) hmod_ne] at hrv
        exact Or.inl (.step hq_old hp0 hle hhor hrv)
      · rw [hnew_pv] at hrv
        injection hrv with h1; injection h1 with _ h2; subst h2
        exact Or.inl (.head hinsH hp0 hle hhor hold_rd)
  refine ⟨⟨fun i hi => ?_, fun p hpr => ?_⟩, hhd'⟩
  · obtain ⟨hv, hrv, hb⟩ := hhd' i hi
    exact ⟨hv, hrv, by omega⟩
  · have hp_pos := (prevReachable_pos hpr).1
    rcases hreach_inv p hpr with hp_old | rfl
    · have hp_lt : p < str := prevReachable_lt_str hvpc hhd hsum hp_old
      have hp_hor : strstart < p + wsize := (prevReachable_pos hp_old).2
      have hmod_ne : p % wsize ≠ str % wsize := mod_ne_of_lt_diff_lt hp_lt (by omega)
      obtain ⟨pv, hrv, hlt⟩ := hvpc.2 p hp_old
      exact ⟨pv, (hoth_pv (p % wsize) (Nat.mod_lt p hwpos) hmod_ne).trans hrv, hlt⟩
    · exact ⟨oldHv, hnew_pv, by omega⟩

private theorem slidPrevReachable_bounds {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart ins p : Nat}
    (hsov : SlidOnceValid tags m headBid prevBid hsize wsize strstart ins)
    (hhd2w : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      hv.toNat < 2 * wsize)
    (hpr : SlidPrevReachable tags m headBid prevBid hsize wsize strstart p) :
    p < wsize ∧ strstart < p + wsize ∧ p + ins < strstart := by
  induction hpr with
  | @head i hv hi hgt _ hhor hrv =>
    obtain ⟨hv1, hrv1, hb1⟩ := hsov.1 i hi
    obtain ⟨hv2, hrv2, hb2⟩ := hhd2w i hi
    rw [hrv] at hrv1 hrv2
    injection hrv1 with e1; injection e1 with _ b1; subst b1
    injection hrv2 with e2; injection e2 with _ b2; subst b2
    omega
  | @step q pv hq hgt _ hhor hrv ih =>
    obtain ⟨pv0, hrv0, hlt0⟩ := hsov.2 q hq
    rw [hrv] at hrv0; injection hrv0 with e1; injection e1 with _ b1; subst b1
    have hle : wsize ≤ pv.toNat := by omega
    simp only [hle, ↓reduceIte] at hlt0
    omega

/-- Hash insertion at `str = strstart - ins` (`1 ≤ ins`, `str < 2 * wsize`) preserves `SlidOnceValid`. -/
theorem slidOnceValid_insert_step {tags : TypeEnv} {m m' : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart str ins insH : Nat} {oldHv : BitVec 16}
    (hinsH : insH < hsize) (hwpos : 0 < wsize)
    (hsum : str + ins = strstart) (hins1 : 1 ≤ ins)
    (hstr2w : str < 2 * wsize) (hstr16 : str < 65536)
    (hnew_hd : Sem.readVal tags m' headBid (Int64.ofNat (2 * insH)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 str)))
    (hoth_hd : ∀ i < hsize, i ≠ insH →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16))
    (_hnew_pv : Sem.readVal tags m' prevBid (Int64.ofNat (2 * (str % wsize))) (.int .u16) =
      some (.int .u16 oldHv))
    (hoth_pv : ∀ j < wsize, j ≠ str % wsize →
      Sem.readVal tags m' prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m prevBid (Int64.ofNat (2 * j)) (.int .u16))
    (hsov : SlidOnceValid tags m headBid prevBid hsize wsize strstart ins)
    (hhd2w : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      hv.toNat < 2 * wsize) :
    SlidOnceValid tags m' headBid prevBid hsize wsize strstart (ins - 1) ∧
    (∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      hv.toNat < 2 * wsize) := by
  have hstr_nat : (BitVec.ofNat 16 str).toNat = str := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstr16]
  have hmod_disj : ∀ q, q < wsize → strstart < q + wsize → q + ins < strstart →
      q % wsize ≠ str % wsize := by
    intro q hqw hqhor hqins
    rw [Nat.mod_eq_of_lt hqw]
    by_cases hlt : str < wsize
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hsub_lt : str - wsize < wsize := by omega
      have hmod_str : str % wsize = str - wsize := by
        calc str % wsize
          _ = ((str - wsize) + wsize) % wsize := by rw [Nat.sub_add_cancel (by omega)]
          _ = str - wsize := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      rw [hmod_str]; omega
  have hreach_old : ∀ p, SlidPrevReachable tags m' headBid prevBid hsize wsize strstart p →
      SlidPrevReachable tags m headBid prevBid hsize wsize strstart p := by
    intro p hpr
    induction hpr with
    | @head i hv hi hgt hle hhor hrv =>
      by_cases heq : i = insH
      · exfalso; subst heq; rw [hnew_hd] at hrv
        injection hrv with h1; injection h1 with _ h2; subst h2; omega
      · rw [hoth_hd i hi heq] at hrv
        exact .head hi hgt hle hhor hrv
    | @step q pv hq hgt hle hhor hrv ih =>
      obtain ⟨hqw, hqhor, hqins⟩ := slidPrevReachable_bounds hsov hhd2w ih
      rw [hoth_pv (q % wsize) (Nat.mod_lt q hwpos) (hmod_disj q hqw hqhor hqins)] at hrv
      exact .step ih hgt hle hhor hrv
  refine ⟨⟨fun i hi => ?_, fun p hpr => ?_⟩, fun i hi => ?_⟩
  · by_cases heq : i = insH
    · subst heq; exact ⟨BitVec.ofNat 16 str, hnew_hd, by rw [hstr_nat]; omega⟩
    · obtain ⟨hv, hrv, hb⟩ := hsov.1 i hi
      exact ⟨hv, (hoth_hd i hi heq).trans hrv, by omega⟩
  · have hp_old := hreach_old p hpr
    obtain ⟨hpw, hphor, hpins⟩ := slidPrevReachable_bounds hsov hhd2w hp_old
    obtain ⟨pv, hrv, hlt⟩ := hsov.2 p hp_old
    exact ⟨pv, (hoth_pv (p % wsize) (Nat.mod_lt p hwpos) (hmod_disj p hpw hphor hpins)).trans hrv, hlt⟩
  · by_cases heq : i = insH
    · subst heq; exact ⟨BitVec.ofNat 16 str, hnew_hd, by rw [hstr_nat]; exact hstr2w⟩
    · obtain ⟨hv, hrv, hb⟩ := hhd2w i hi
      exact ⟨hv, (hoth_hd i hi heq).trans hrv, hb⟩

/-- Window slide + `slide_hash` transfers `ValidPrevChain ... strstart0` (`wsize ≤ strstart0`)
to `ValidPrevChain ... (strstart0 - wsize)` and preserves the strict `head` bound. -/
theorem validPrevChain_of_slide {tags : TypeEnv} {m m' : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart0 ins0 ins1 : Nat}
    (hwpos : 0 < wsize) (hwle : wsize ≤ strstart0) (hins_le : ins1 ≤ ins0)
    (hhd_slide : ∀ i < hsize, ∀ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        some (.int .u16 (if wsize ≤ hv.toNat then BitVec.ofNat 16 (hv.toNat - wsize) else 0#16)))
    (hpv_slide : ∀ j < wsize, ∀ pv : BitVec 16,
      Sem.readVal tags m prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 pv) →
      Sem.readVal tags m' prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        some (.int .u16 (if wsize ≤ pv.toNat then BitVec.ofNat 16 (pv.toNat - wsize) else 0#16)))
    (hvpc : ValidPrevChain tags m headBid prevBid hsize wsize strstart0)
    (hhd_strict : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + ins0 < strstart0)) :
    ValidPrevChain tags m' headBid prevBid hsize wsize (strstart0 - wsize) ∧
    (∀ i < hsize, ∃ hv' : BitVec 16,
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv') ∧
      (hv'.toNat = 0 ∨ hv'.toNat + ins1 < strstart0 - wsize)) := by
  have hsub16 : ∀ bv : BitVec 16, (BitVec.ofNat 16 (bv.toNat - wsize)).toNat = bv.toNat - wsize := by
    intro bv
    have hlt : bv.toNat - wsize < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) bv.isLt
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hhd_strict' : ∀ i < hsize, ∃ hv' : BitVec 16,
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv') ∧
      (hv'.toNat = 0 ∨ hv'.toNat + ins1 < strstart0 - wsize) := by
    intro i hi
    obtain ⟨hv, hrv, hb⟩ := hhd_strict i hi
    refine ⟨if wsize ≤ hv.toNat then BitVec.ofNat 16 (hv.toNat - wsize) else 0#16,
      hhd_slide i hi hv hrv, ?_⟩
    by_cases hge : wsize ≤ hv.toNat
    · simp only [hge, ↓reduceIte, hsub16]; omega
    · simp [hge]
  have hreach_lift : ∀ p', PrevReachable tags m' headBid prevBid hsize wsize (strstart0 - wsize) p' →
      PrevReachable tags m headBid prevBid hsize wsize strstart0 (p' + wsize) := by
    intro p' hpr'
    induction hpr' with
    | @head i hv' hi hp0' hle' hhor' hrv' =>
      obtain ⟨hv, hrv, _⟩ := hhd_strict i hi
      have hrv_m' := hhd_slide i hi hv hrv
      rw [hrv'] at hrv_m'
      injection hrv_m' with e1; injection e1 with _ b1
      by_cases hge : wsize ≤ hv.toNat
      · simp only [hge, ↓reduceIte] at b1; subst b1
        rw [hsub16] at hp0' hle' hhor' ⊢
        rw [Nat.sub_add_cancel hge]
        exact .head hi (by omega) (by omega) (by omega) hrv
      · simp only [hge, ↓reduceIte] at b1; subst b1; simp at hp0'
    | @step q' pv' _ hp0' hle' hhor' hrv' ih =>
      obtain ⟨pv, hrv_m, _⟩ := hvpc.2 (q' + wsize) ih
      have hrv_p := hrv_m
      rw [Nat.add_mod_right] at hrv_p
      have hrv_m' := hpv_slide (q' % wsize) (Nat.mod_lt q' hwpos) pv hrv_p
      rw [hrv'] at hrv_m'
      injection hrv_m' with e1; injection e1 with _ b1
      by_cases hge : wsize ≤ pv.toNat
      · simp only [hge, ↓reduceIte] at b1; subst b1
        rw [hsub16] at hp0' hle' hhor' ⊢
        rw [Nat.sub_add_cancel hge]
        exact .step ih (by omega) (by omega) (by omega) hrv_m
      · simp only [hge, ↓reduceIte] at b1; subst b1; simp at hp0'
  refine ⟨⟨fun i hi => ?_, fun p' hpr' => ?_⟩, hhd_strict'⟩
  · obtain ⟨hv', hrv', hb'⟩ := hhd_strict' i hi
    exact ⟨hv', hrv', by omega⟩
  · have hp0' := (prevReachable_pos hpr').1
    have hpr_m := hreach_lift p' hpr'
    obtain ⟨pv, hrv_m, hlt_m⟩ := hvpc.2 (p' + wsize) hpr_m
    rw [Nat.add_mod_right] at hrv_m
    refine ⟨if wsize ≤ pv.toNat then BitVec.ofNat 16 (pv.toNat - wsize) else 0#16,
      hpv_slide (p' % wsize) (Nat.mod_lt p' hwpos) pv hrv_m, ?_⟩
    by_cases hge : wsize ≤ pv.toNat
    · simp only [hge, ↓reduceIte, hsub16]; omega
    · simp only [hge, ↓reduceIte]; exact hp0'

/-- After `slide_hash` on a `head` table whose entries satisfy `hv.toNat < 2 * wsize`, every new
entry satisfies `hv'.toNat < wsize` (`< 2 * wsize`), so `SlidOnceValid` holds vacuously. -/
theorem slidOnceValid_of_slide {tags : TypeEnv} {m m' : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart1 ins1 : Nat}
    (hwpos : 0 < wsize)
    (hhd_slide : ∀ i < hsize, ∀ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        some (.int .u16 (if wsize ≤ hv.toNat then BitVec.ofNat 16 (hv.toNat - wsize) else 0#16)))
    (hhd2w : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      hv.toNat < 2 * wsize) :
    SlidOnceValid tags m' headBid prevBid hsize wsize strstart1 ins1 ∧
    (∀ i < hsize, ∃ hv' : BitVec 16,
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv') ∧
      hv'.toNat < 2 * wsize) := by
  have hhd_w : ∀ i < hsize, ∃ hv' : BitVec 16,
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv') ∧
      hv'.toNat < wsize := by
    intro i hi
    obtain ⟨hv, hrv, hlt2w⟩ := hhd2w i hi
    refine ⟨if wsize ≤ hv.toNat then BitVec.ofNat 16 (hv.toNat - wsize) else 0#16,
      hhd_slide i hi hv hrv, ?_⟩
    by_cases hge : wsize ≤ hv.toNat
    · have hsub16 : hv.toNat - wsize < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hv.isLt
      simp only [hge, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub16]
      omega
    · simp only [hge, ↓reduceIte]; exact hwpos
  refine ⟨⟨fun i hi => ?_, fun p hpr => ?_⟩, fun i hi => ?_⟩
  · obtain ⟨hv', hrv', hlt⟩ := hhd_w i hi
    exact ⟨hv', hrv', Or.inl (Nat.le_of_lt hlt)⟩
  · exfalso
    induction hpr with
    | @head i hv' hi hgt _ _ hrv' =>
      obtain ⟨hv0, hrv0, hlt0⟩ := hhd_w i hi
      rw [hrv'] at hrv0
      injection hrv0 with e1; injection e1 with _ b1; subst b1
      omega
    | step _ _ _ _ _ ih => exact ih
  · obtain ⟨hv', hrv', hlt⟩ := hhd_w i hi
    exact ⟨hv', hrv', by omega⟩

/-- `ErrnoReadable` across `read_buf`: the only bytes it can write are `[buf, buf + r)`, which become
`Readable` (copied from `next_in`), so this follows from `ReadBufPost` (no post clause needed), given that the
stream cell is not the errno block. -/
theorem ErrnoReadable.of_readBufPost {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : ReadBufPost prog gEnv m0 os0 m os args ret m' os')
    (hsb : ∀ sb soff, args.head? = some (.ptr sb soff) → sb ≠ os.errnoBlk)
    (h : ErrnoReadable m os) : ErrnoReadable m' os' := by
  obtain ⟨hos, _, strmPtr, bufPtr, size, sb, soff, dw, nI, nI', aI, aI', r, hargs, hsp,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos, _, hfp, _, _, _⟩ := hp
  subst hsp hargs
  rw [hos]
  have hse : sb ≠ os.errnoBlk := hsb sb soff rfl
  obtain ⟨eblk, heb, hc⟩ := h
  have hs : (m.blocks os.errnoBlk).isSome = true := by rw [heb]; rfl
  by_cases hrz : r.toNat > 0
  · obtain ⟨ib, ioff, bb, boff, _, hbp, _, _, hrd, hpres⟩ := hpos hrz
    subst hbp
    by_cases hbe : bb = os.errnoBlk
    · subst hbe
      obtain ⟨blk1, hb1, hby⟩ := hpres.2 eblk heb
      have hcon := BytesConcAt.of_readable hrd blk1 hb1
      refine ⟨blk1, hb1, fun i hi => ?_⟩
      by_cases hin : boff.toInt.toNat ≤ i ∧ i < boff.toInt.toNat + r.toNat
      · exact hcon i hin.1 hin.2
      · obtain ⟨_, _, blk0, hp0, hb0, hin0, _⟩ := hrd
        injection hp0 with e1 e2; subst e2
        have h0 := (inBounds_iff.mp hin0).1
        rw [hby i (by omega)]; exact hc i hi
    · exact ⟨eblk, (hfp.1 _ hs (fun hA => hA.elim (fun h => hse h.symm)
        (fun h => hbe (by simpa [PtrBlock] using h.2)))).trans heb, hc⟩
  · exact ⟨eblk, (hfp.1 _ hs (fun hA => hA.elim (fun h => hse h.symm) (fun h => hrz h.1))).trans heb, hc⟩

end Zlib.Proof
