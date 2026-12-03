import Zlib.Proof.Inflate.SyncCopy
import Zlib.Proof.Core.AutoHelpers

/-!
# Safety & Bounded-Termination Proofs for `inflateGetHeader` and `inflateCopy`
(`Zlib.Proof.InflateCopy`)
-/

namespace Zlib.Proof.InflateCopy

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof
  Zlib.Proof.InflateReset Zlib.Proof.InflateInit Zlib.Proof.InflateAux
  Zlib.Proof.InflateSyncCopy

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

private abbrev BV32 := BitVec IntKind.i32.bits
private abbrev BVU32 := BitVec IntKind.u32.bits
private abbrev BV64 := BitVec IntKind.u64.bits

private theorem streamStateBlock_live {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {sb : BlockId} {soff : Int64}
    {stBid : BlockId}
    (hs : readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr stBid 0)) :
    ∃ blk, m.blocks sb = some blk := by
  have hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" =
      some (56, .ptr (.structTy "internal_state")) :=
    h.base.prog_tags_eq ▸ fieldLayout_z_stream_s_state
  unfold readField? at hs
  rw [hfl] at hs
  dsimp only [bind, Option.bind] at hs
  unfold Sem.readVal Mem.readBytes at hs
  cases hb : m.blocks sb with
  | some blk => exact ⟨blk, rfl⟩
  | none => exfalso; simp [hb, CTy.unqual, bind, Option.bind] at hs

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "vc_decl_state" : tactic => `(tactic| (
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩))

set_option hygiene false in
local macro "symheap_write_bu2v " sh:ident " , " hbu:ident " , " fld:term " , " fd:term " , " val:term : tactic => `(tactic| (
  refine SymHeap2.vc_assign_eq2_by_mem_bu2 $sh $hbu (cv := $val)
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh $hbu))

/-! ## Shared Compatibility Shims (also exported to `InflateCore`) -/

theorem _root_.VCGen.BlockWrittenAt.meta {blk blk' : Block} {off : Int64} {bytes : List MemByte}
    (h : BlockWrittenAt blk blk' off bytes) : BlockMetaEq blk blk' := h.1

theorem _root_.VCGen.BlockWrittenAt.written {blk blk' : Block} {off : Int64} {bytes : List MemByte}
    (h : BlockWrittenAt blk blk' off bytes) (j : Nat) (hj : j < bytes.length) :
    blk'.bytes (off.toInt.toNat + j) = bytes[j] := by
  have hi := h.2 (off.toInt.toNat + j)
  have hin : off.toInt.toNat ≤ off.toInt.toNat + j ∧ off.toInt.toNat + j < off.toInt.toNat + bytes.length :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
  simp only [hin, and_self, ↓reduceIte, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj] at hi
  exact hi

theorem _root_.VCGen.BlockWrittenAt.preserved {blk blk' : Block} {off : Int64} {bytes : List MemByte}
    (h : BlockWrittenAt blk blk' off bytes) (i : Nat)
    (hout : i < off.toInt.toNat ∨ off.toInt.toNat + bytes.length ≤ i) :
    blk'.bytes i = blk.bytes i := by
  have hi := h.2 i
  have hnin : ¬ (off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bytes.length) := by omega
  simp only [hnin, ↓reduceIte] at hi
  exact hi

theorem _root_.VCGen.StructLayoutOK.fieldSizeEq {tags : TypeEnv} {schema : StructSchema}
    (hok : StructLayoutOK tags schema) (fd : FieldDesc) (hmem : fd ∈ schema.fields) :
    sizeofTy tags fd.ty = fd.sz := (hok.fieldSizesAligns fd hmem).1

theorem _root_.VCGen.StructLayoutOK.fieldAlignEq {tags : TypeEnv} {schema : StructSchema}
    (hok : StructLayoutOK tags schema) (fd : FieldDesc) (hmem : fd ∈ schema.fields) :
    alignofTy tags fd.ty = fd.align := (hok.fieldSizesAligns fd hmem).2

theorem _root_.VCGen.StructLayoutOK.fieldInBounds {tags : TypeEnv} {schema : StructSchema}
    (hok : StructLayoutOK tags schema) (fd : FieldDesc) (hmem : fd ∈ schema.fields) :
    fd.off + fd.sz ≤ schema.size := (hok.fieldMeta hmem).2.1

theorem _root_.VCGen.StructLayoutOK.fieldAlignDiv {tags : TypeEnv} {schema : StructSchema}
    (hok : StructLayoutOK tags schema) (fd : FieldDesc) (hmem : fd ∈ schema.fields) :
    fd.align ∣ schema.align ∧ fd.align ∣ fd.off := (hok.fieldMeta hmem).2.2

theorem _root_.Machine.Mem.lt_nextBlock_of_some {m : Mem} {b : BlockId} {blk : Block}
    (hs : m.blocks b = some blk) : b < m.nextBlock :=
  Nat.lt_of_not_ge fun hge => by rw [m.fresh b hge] at hs; cases hs

theorem _root_.Zlib.Proof.NoHeapLeak.of_roExt {m m' : Mem} {owned' : BlockSet}
    (hro : ROExt m m') : NoHeapLeak m m' owned' := by
  intro b blk hs hk
  rcases Nat.lt_or_ge b m.nextBlock with hlt | hge
  · exact Or.inl (by rw [← hro.2.1 b hlt, hs]; rfl)
  · obtain ⟨hgl, _⟩ := hro.2.2 b blk hge hs
    rw [hgl] at hk; cases hk

theorem m0_fresh_of_m_none_copy {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {b : BlockId} (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hnone : m.blocks b = none) :
    (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
  have hne : b ≠ os0.errnoBlk := fun heq => by
    subst heq; obtain ⟨_, heb, _⟩ := hlib.2.2.errnoValid
    rw [hlib.2.2.errnoBlkEq, hnone] at heb; cases heb
  refine ⟨?_, hne⟩
  cases hm0b : m0.blocks b with
  | none => rfl
  | some _ =>
    have heq := hlib.2.2.roGlobals b (by simp [hm0b]) hne
    rw [hnone, hm0b] at heq; cases heq

private theorem decay_eq_unqual_decay : ∀ (ty : CTy), ty.decay = ty.unqual.decay
  | .const_ t => decay_eq_unqual_decay t
  | .typedef _ t => decay_eq_unqual_decay t
  | .void | .int _ | .bitField _ _ _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

private theorem option_eq_none_or_some {α : Type _} (o : Option α) :
    o = none ∨ ∃ a, o = some a := by
  cases o with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a, rfl⟩

private theorem decay_unqual_of_ptr_copy {pty sty : CTy} (hptr : pty.unqual = .ptr sty) :
    pty.decay.unqual = .ptr sty := by
  rw [decay_eq_unqual_decay, hptr]; rfl

private theorem vcExprR_arrow_array_schema
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x stTag fld : String} {b : BlockId} {off : Int64} {pty sty elTy : CTy} {arrSz : Option Nat}
    {schema : StructSchema} {fd : FieldDesc}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (resOff : Int64)
    (hok : StructLayoutOK prog.tags schema)
    (hx : s.regs.lookup x = some (.ptr b off, pty))
    (hpty : isScalarPlaceTy pty = true := by decide)
    (hnmv : x ∉ mv := by decide)
    (hptr : pty.unqual = .ptr sty := by rfl)
    (hu : sty.unqual = .structTy stTag := by rfl)
    (hty : schema.ty = .structTy stTag := by rfl)
    (hf : schema.field? fld = some fd := by zlib_schema_field_tac)
    (harr : fd.ty.unqual = .array elTy arrSz := by rfl)
    (hoff : Int64.ofInt (off.toInt + (fd.off : Int)) = resOff := by decide)
    (hk : K (.ptr b resOff) (.ptr elTy) s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.arrow (.var x) fld) K := by
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? prog.tags sty fld = some (fd.off, fd.ty) := by
    rw [← fieldLayout?_unqual, hu, ← hty, ← hname_fd]
    exact hok.fieldLayoutSome fd hmem_fd
  have hdec : fd.ty.decay = .ptr elTy := by
    rw [decay_eq_unqual_decay, harr]; rfl
  unfold vcExprR
  unfold vcExprR
  rw [hx]
  refine ⟨hpty, hnmv, Val.noConfusion, ?_⟩
  dsimp only
  rw [decay_unqual_of_ptr_copy hptr]
  dsimp only
  rw [hfl]
  dsimp only
  unfold vcReadHeapPlace
  rw [harr]
  dsimp only
  rw [hoff, hdec]
  exact hk

private theorem evalPtrDiff_codes_reloc {tags : TypeEnv} {m : Mem} {stBid : BlockId} {stblk : Block}
    {elemTy : CTy} {k : Nat}
    (hk : k ≤ 1732)
    (hst : m.blocks stBid = some stblk)
    (hsz_st : 8328 ≤ stblk.size)
    (hsz_el : sizeofTy tags elemTy = 4) :
    evalPtrDiff zlibPointerConfig tags m
      (.ptr stBid (Int64.ofNat (1384 + 4 * k))) (.ptr stBid 1384) elemTy =
      some (.int .i64 (BitVec.ofInt 64 (k : Int))) := by
  have h1384 : (1384 : Int64).toInt = 1384 := by decide
  have hoff_i : (Int64.ofNat (1384 + 4 * k)).toInt = ((1384 + 4 * k : Nat) : Int) := by
    change (Int64.ofInt ((1384 + 4 * k : Nat) : Int)).toInt = _
    exact int64_ofInt_toInt (by omega) (by omega)
  have hg0 : (guard (stBid == stBid) : Option Unit) = some () := by
    rw [beq_self_eq_true]; rfl
  have hbd : ((0 ≤ (Int64.ofNat (1384 + 4 * k)).toInt &&
      (Int64.ofNat (1384 + 4 * k)).toInt ≤ (stblk.size : Int) &&
      0 ≤ (1384 : Int64).toInt &&
      (1384 : Int64).toInt ≤ (stblk.size : Int)) : Bool) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    simp only [decide_eq_true_eq]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have hg1 : (guard (0 ≤ (Int64.ofNat (1384 + 4 * k)).toInt &&
      (Int64.ofNat (1384 + 4 * k)).toInt ≤ (stblk.size : Int) &&
      0 ≤ (1384 : Int64).toInt &&
      (1384 : Int64).toInt ≤ (stblk.size : Int)) : Option Unit) = some () := by
    rw [hbd]; rfl
  have hmax4 : max (1 : Int) (sizeofTy tags elemTy : Int) = 4 := by
    rw [hsz_el]; decide
  have hmod : (((Int64.ofNat (1384 + 4 * k)).toInt - (1384 : Int64).toInt) %
      max (1 : Int) (sizeofTy tags elemTy : Int) == 0) = true := by
    rw [hmax4, beq_iff_eq]; omega
  have hg2 : (guard (((Int64.ofNat (1384 + 4 * k)).toInt - (1384 : Int64).toInt) %
      max (1 : Int) (sizeofTy tags elemTy : Int) == 0) : Option Unit) = some () := by
    rw [hmod]; rfl
  have hdiv : ((Int64.ofNat (1384 + 4 * k)).toInt - (1384 : Int64).toInt) /
      max (1 : Int) (sizeofTy tags elemTy : Int) = (k : Int) := by
    rw [hmax4]; omega
  have hinr : IntKind.i64.inRange (k : Int) = true := by
    change (decide (-(2 ^ 63 : Int) ≤ (k : Int)) && decide ((k : Int) ≤ (2 ^ 63 : Int) - 1)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega
  unfold evalPtrDiff
  (try dsimp only [bind, Option.bind])
  rw [hg0]; (try dsimp only [bind, Option.bind])
  rw [hst]; (try dsimp only [bind, Option.bind])
  rw [hg1]; (try dsimp only [bind, Option.bind])
  rw [hg2]; (try dsimp only [bind, Option.bind])
  rw [hdiv]
  unfold ofIntExact
  rw [hinr]; rfl

private theorem evalPtrAdd_codes_reloc {tags : TypeEnv} {m : Mem} {cBid : BlockId} {cblk : Block}
    {k : Nat}
    (hk : k ≤ 1732)
    (hc : m.blocks cBid = some cblk)
    (hsz_c : 8328 ≤ cblk.size)
    (hsz_code : sizeofTy tags codeCTy = 4) :
    evalPtrAdd zlibPointerConfig tags m (.ptr cBid 1384) codeCTy (k : Int) =
      some (.ptr cBid (Int64.ofNat (1384 + 4 * k))) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hc0 : (((0 : Nat) : Int) == 0 && zlibPointerConfig.allowAddZeroAny) = true := by decide
    unfold evalPtrAdd
    simp only [hc0, ↓reduceIte]; rfl
  · have hcf : (((k : Int) == 0 && zlibPointerConfig.allowAddZeroAny)) = false :=
      Bool.eq_false_iff.mpr fun h => hk0 (by
        have h1 := (Bool.and_eq_true _ _).mp h
        rw [beq_iff_eq] at h1; omega)
    have h1384 : (1384 : Int64).toInt = 1384 := by decide
    have hmax4 : max (1 : Int) (sizeofTy tags codeCTy : Int) = 4 := by rw [hsz_code]; decide
    have hbd : ((0 ≤ (1384 : Int64).toInt + (k : Int) * max (1 : Int) (sizeofTy tags codeCTy : Int) &&
        (1384 : Int64).toInt + (k : Int) * max (1 : Int) (sizeofTy tags codeCTy : Int) ≤ (cblk.size : Int)) : Bool) = true := by
      rw [hmax4, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      omega
    have hg : (guard (0 ≤ (1384 : Int64).toInt + (k : Int) * max (1 : Int) (sizeofTy tags codeCTy : Int) &&
        (1384 : Int64).toInt + (k : Int) * max (1 : Int) (sizeofTy tags codeCTy : Int) ≤ (cblk.size : Int)) : Option Unit) = some () := by
      rw [hbd]; rfl
    unfold evalPtrAdd
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    (try dsimp only [bind, Option.bind])
    rw [hc]; (try dsimp only [bind, Option.bind])
    rw [hg]; (try dsimp only [bind, Option.bind])
    change some (Val.ptr cBid _) = some (Val.ptr cBid _)
    congr 2
    rw [hmax4, h1384]
    have hsum : (1384 : Int) + (k : Int) * 4 = ((1384 + 4 * k : Nat) : Int) := by omega
    rw [hsum]; rfl

private theorem vcBinary_codes_reloc {tags : TypeEnv} {m : Mem}
    {stBid cBid : BlockId} {stblk cblk : Block} {elemTy : CTy} {k : Nat}
    {K : Val → CTy → Prop}
    (hk : k ≤ 1732)
    (hst : m.blocks stBid = some stblk)
    (hsz_st : 8328 ≤ stblk.size)
    (hc : m.blocks cBid = some cblk)
    (hsz_c : 8328 ≤ cblk.size)
    (hsz_el : sizeofTy tags elemTy = 4)
    (hsz_code : sizeofTy tags codeCTy = 4)
    (hK : K (.ptr cBid (Int64.ofNat (1384 + 4 * k))) (.ptr codeCTy)) :
    vcBinary zlibPointerConfig tags m .sub
      (.ptr stBid (Int64.ofNat (1384 + 4 * k))) (.ptr elemTy)
      (.ptr stBid 1384) (.ptr codeCTy) fun rv rt =>
      vcBinary zlibPointerConfig tags m .add
        (.ptr cBid 1384) (.ptr codeCTy) rv rt K := by
  have hdiff := evalPtrDiff_codes_reloc hk hst hsz_st hsz_el
  have hadd := evalPtrAdd_codes_reloc hk hc hsz_c hsz_code
  have hbv_i : (BitVec.ofInt IntKind.i64.bits (k : Int)).toInt = (k : Int) := by
    rw [BitVec.toInt_ofInt, show IntKind.i64.bits = 64 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hab1 : Sem.applyBinary zlibPointerConfig tags m .sub
      (.ptr stBid (Int64.ofNat (1384 + 4 * k))) (.ptr elemTy)
      (.ptr stBid 1384) (.ptr codeCTy) =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits (k : Int)), .int .i64) := by
    change Option.map (·, CTy.int .i64)
      (evalPtrDiff zlibPointerConfig tags m
        (.ptr stBid (Int64.ofNat (1384 + 4 * k))) (.ptr stBid 1384) elemTy) = _
    rw [hdiff]; rfl
  have hab2 : Sem.applyBinary zlibPointerConfig tags m .add
      (.ptr cBid 1384) (.ptr codeCTy)
      (.int .i64 (BitVec.ofInt IntKind.i64.bits (k : Int))) (.int .i64) =
      some (.ptr cBid (Int64.ofNat (1384 + 4 * k)), .ptr codeCTy) := by
    change Option.map (·, CTy.ptr codeCTy)
      (evalPtrAdd zlibPointerConfig tags m (.ptr cBid 1384) codeCTy
        (BitVec.ofInt IntKind.i64.bits (k : Int)).toInt) = _
    rw [hbv_i, hadd]; rfl
  unfold vcBinary
  change match Sem.applyBinary zlibPointerConfig tags m .sub
      (.ptr stBid (Int64.ofNat (1384 + 4 * k))) (.ptr elemTy)
      (.ptr stBid 1384) (.ptr codeCTy) with
    | some (rv, rt) => vcBinary zlibPointerConfig tags m .add (.ptr cBid 1384) (.ptr codeCTy) rv rt K
    | none => False
  rw [hab1]; dsimp only
  unfold vcBinary
  change match Sem.applyBinary zlibPointerConfig tags m .add
      (.ptr cBid 1384) (.ptr codeCTy)
      (.int .i64 (BitVec.ofInt IntKind.i64.bits (k : Int))) (.int .i64) with
    | some (rv, rt) => K rv rt
    | none => False
  rw [hab2]
  exact hK

private noncomputable def inflateMarkSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (inflateStateCheckSpec h userExt).spec

/-! ## 1. `inflateGetHeader` (`ContractSafe`) -/

def InflateGetHeaderPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr headPtr, args = [strmPtr, headPtr] ∧
    (strmPtr = .null ∨
     ∃ sb soff iw hb hoff, strmPtr = .ptr sb soff ∧ headPtr = .ptr hb hoff ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       TypedCell prog.tags m headPtr (.structTy "gz_header_s") ∧
       hb ∉ iw.ownedList ∧
       SeparatedSlices headPtr (sizeofTy prog.tags (.structTy "gz_header_s"))
         strmPtr (sizeofTy prog.tags (.structTy "z_stream_s")) ∧
       sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList)

def InflateGetHeaderPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr headPtr r, args = [strmPtr, headPtr] ∧ ret = .int .i32 r ∧
    (MemBlocksUnchanged m m' ∨
     ∃ sb soff iw hb hoff, strmPtr = .ptr sb soff ∧ headPtr = .ptr hb hoff ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       InflateStateInv prog.tags gEnv m' strmPtr iw ∧
       LocalEffect m m' os os [(hb, hoff.toInt.toNat, hoff.toInt.toNat + 80)]
         (fun b => b = iw.stBid) (fun _ => False) (fun _ => False))

private def inflateGetHeaderAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateGetHeader.body

private theorem inflateGetHeaderAnn_erase :
    inflateGetHeaderAnn.erase = inflateTU_fn_inflateGetHeader.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateGetHeader.body

theorem inflateGetHeader_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateMarkSpecs h userExt)
      inflateTU_fn_inflateGetHeader inflateGetHeaderAnn
      (InflateGetHeaderPre prog gEnv m0 os0) (InflateGetHeaderPost prog gEnv m0 os0) := by
  let fchk := inflateStateCheckSpec h userExt
  have hsym_chk : fchk.spec.sym = "inflateStateCheck" := fchk.sym_eq
  have hctr_chk : (inflateMarkSpecs h userExt).toContracts "inflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [inflateMarkSpecs]
    rw [SpecEnv.toContracts_apply, ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, headPtr, rfl, hst_or⟩
  dsimp only [inflateTU_fn_inflateGetHeader, inflateGetHeaderAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  vc_decl_state
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  rcases hst_or with rfl | ⟨sb, soff, iw, hb, hoff, rfl, rfl, hiw, htc_s, htc_h, hhb_not_own, hsep, hsb_not_own, hfresh⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨nofun, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [InflateStateInv, readField?] at hbad
    subst hrv1
    exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', .null, headPtr, _, rfl, rfl, Or.inl hmu⟩,
      fun hc => False.elim (hc (by decide))⟩
  · have hne_hb_st : hb ≠ iw.stBid := fun heq => hhb_not_own (heq ▸ by simp [InflateWitness.ownedList])
    have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨nofun, ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · cases hbad
      · exact hr
    subst hrv0
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hok_s := zStreamLayoutOK_of_init h
    have hok_i := inflateStateLayoutOK_of_init h
    have hok_h := gzHeaderLayoutOK_of_init h
    have hcomp_i := inflateStateSchemaComplete_of_init h
    rcases hiw.2.2.2.2.2.2.2.2.2.1 with ⟨wrap0, hwrap_f, hwr_lo, hwr_hi, hwr_ne4⟩
    obtain ⟨_, _, hwrap_rv⟩ := readVal_i32_of_readIntField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hwrap_f
    have sh := (SymHeap2.init (os := os) hne_hb_st
      (TypedCell.to_structAt_empty hok_h htc_h) (hiw.to_structAt_empty h)).withField2
      (fld := "wrap") (by zlib_schema_field_tac) hwrap_rv |>.step_roExt (MemUnchanged.roExt hmu)
    have hbu2 : BytesOutside m m_chk iw.stBid 0 inflateStateSchema [] :=
      BytesOutside.step_other (BytesOutside.init m iw.stBid 0 inflateStateSchema) (hmu.2 iw.stBid)
    -- `state = (struct inflate_state FAR *)strm->state;`
    vc_step; try rw [vcExprR_cast_mk]
    refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
      (by zlib_schema_field_tac) (by decide)
      ((readField?_congr_block prog.tags (hmu.2 sb)).trans hiw.2.2.1) ?_
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, Sem.assignOpToBin?, vcBindVal]
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨by decide, trivial, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
    rintro _ rfl
    -- `if ((state->wrap & 2) == 0) return Z_STREAM_ERROR;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    vc_step; symheap_read; vc_steps
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · vc_steps
      exact ⟨⟨by decide, by decide⟩, rfl, hlib', .ptr sb soff, .ptr hb hoff, _, rfl, rfl, Or.inl hmu⟩
    · -- `state->head = head; head->done = 0; return Z_OK;`
      symheap_write; vc_steps
      symheap_write_bu2v sh , hbu2 , "head" ,
        ⟨"head", 56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))), 8, 8⟩ , (.ptr hb hoff)
      (try rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]); symheap_write; vc_steps
      refine SymHeap2.vc_assign_eq1_by_mem_bu2 sh hbu2 (cv := .int .i32 0)
        (StructSchema.field?_mem (by dsimp only [gzHeaderSchema]; vc_schema_field_tac :
          gzHeaderSchema.field? "done" = some ⟨"done", 72, .int .i32, 4, 4⟩)).1
        rfl rfl (by decide) (fun _ hp => by cases hp)
        (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]) ⟨_, rfl⟩ ?_
      try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
      intro m' sh' hbu2'
      vc_steps
      have heff := LocalEffect.range2_to_range1_block2 hne_hb_st sh'.eff
      have hsb_some : (m.blocks sb).isSome = true := by
        have hst_f := hiw.2.2.1
        obtain ⟨_, live⟩ := streamStateBlock_live h hst_f
        simp [live]
      have hne_sb_st : sb ≠ iw.stBid := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
      have hsb_fields : ∀ fld ∈ ["state", "zalloc", "zfree", "opaque"],
          readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
            readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := by
        intro fld hfld
        by_cases hne : hb ≠ sb
        · have hsb_eq := heff.2.2.1 sb hsb_some
            (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne hrb) hne_sb_st id
          exact readField?_congr_block prog.tags hsb_eq
        · have heq : hb = sb := Classical.not_not.mp hne
          subst hb
          have hpres : PreservesOutsideRange m m' sb hoff 80 :=
            LocalEffect.to_preservesOutsideRange heff hne_sb_st id (by
              rintro i ⟨rg, hrg, _, hlo, hhi⟩
              simp only [List.mem_singleton] at hrg
              subst rg
              have hhead0 : 0 ≤ hoff.toInt := by
                obtain ⟨_, _, _, hp, _, _, hin, _⟩ := htc_h
                cases hp
                exact (inBounds_iff.mp hin).1
              dsimp at hlo hhi
              have hhsize : gzHeaderSchema.size = 80 := rfl
              rw [hhsize] at hhi
              omega)
          have hs : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := hok_s.sizeEq
          have hh : sizeofTy prog.tags (.structTy "gz_header_s") = 80 := hok_h.sizeEq
          rw [hh, hs] at hsep
          simp [SeparatedSlices, Zlib.Spec.DisjointByteRanges] at hsep
          have found : ∃ fd, zStreamSchema.field? fld = some fd := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld
            rcases hfld with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
          obtain ⟨fd, hfd⟩ := found
          exact hpres.readField?_of_disjoint_cell hok_s rfl hfd htc_s hsep
      have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b := by
        intro b blk hbm hgl hro
        rcases htc_h with ⟨_, _, hblk0, hpeq0, hhb0, hhp0, _, _⟩; cases hpeq0
        have hne1 : b ≠ hb := fun heq => by subst heq; rw [hhb0] at hbm; cases hbm; rw [hhp0] at hro; cases hro
        have hne2 : b ≠ iw.stBid := fun heq => by
          obtain ⟨_, hstb, hstk, _⟩ := hiw.1; subst heq; rw [hstb] at hbm; cases hbm; rw [hgl] at hstk; cases hstk
        exact heff.2.2.1 b (by simp [hbm])
          (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne1 hrb.symm) hne2 id
      have hoth_st : ∀ fld, fld ≠ "head" →
          readField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" fld =
            readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld :=
        fun fld hne => sh'.readField?_unchanged2 hcomp_i rfl (by simpa using hne)
      have hun : ∀ fld, fld ≠ "head" →
          readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" fld =
            readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
        intro fld hn; unfold readNatField?; rw [hoth_st fld hn]
      have hui : ∀ fld, fld ≠ "head" →
          readIntField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" fld =
            readIntField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld := by
        intro fld hn; unfold readIntField?; rw [hoth_st fld hn]
      have hbytes_hi : ∀ stblk stblk', m.blocks iw.stBid = some stblk → m'.blocks iw.stBid = some stblk' →
          BlockMetaEq stblk stblk' ∧ ∀ i, 168 ≤ i → i < stblk.size → stblk'.bytes i = stblk.bytes i := by
        intro stblk stblk' h1 h2
        obtain ⟨sb', hsb', hmeta, _⟩ := sh'.eff.2.2.2.1 iw.stBid stblk h1 (Or.inl ⟨_, .tail _ (.head _), rfl⟩) id
        rw [h2] at hsb'; cases hsb'
        refine ⟨hmeta, fun i hlo hhi => hbu2' h1 h2 i ?_⟩
        rintro ⟨f, hf_w, hf_m, hflo, hfhi⟩
        simp only [List.mem_singleton] at hf_w
        have hfeq := hok_i.field?_of_mem hf_m; rw [hf_w] at hfeq
        have hfd : inflateStateSchema.field? "head" =
            some ⟨"head", 56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))), 8, 8⟩ := by
          zlib_schema_field_tac
        rw [hfd] at hfeq; injection hfeq with hfq; subst hfq
        have h0 : (0 : Int64).toInt.toNat = 0 := by decide
        rw [h0, Nat.zero_add] at hflo hfhi; dsimp only at hflo hfhi; omega
      obtain ⟨stblk0, hstb0, _⟩ := hiw.1
      obtain ⟨stblk', hstb', _, _⟩ := heff.2.2.2.1 iw.stBid stblk0 hstb0 (Or.inr rfl) id
      rcases hiw.2.2.2.2.2.2.2.1 with ⟨mode0, hm0_f, hm0_lo, hm0_hi⟩
      rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
        ⟨hold0, bits0, _, _, _, _, _, _, _, _, _, _, _, _, hhold0, hbits0, hbits_le0, _⟩
      have hiw' : InflateStateInv prog.tags gEnv m' (.ptr sb soff) iw :=
        InflateStateInv.preserve_low_state_fields hiw rfl hiw.2.1 hsb_fields hroG hbytes_hi ⟨stblk', hstb'⟩
          ⟨mode0, (hun "mode" (by decide)).trans hm0_f, hm0_lo, hm0_hi.1, fun _ => hun "mode" (by decide)⟩
          (fun fld hm => hoth_st fld (by intro h; subst h; simp at hm))
          ⟨.ptr hb hoff, sh'.s2.readField?_eq (fld := "head") (v := .ptr hb hoff), Or.inr ⟨hb, hoff, rfl⟩⟩
          (by simpa [hui "havedict" (by decide)] using hiw.2.2.2.2.2.2.2.2.2.2.2.1)
          ⟨hold0, bits0, (hun "hold" (by decide)).trans hhold0, (hun "bits" (by decide)).trans hbits0, hbits_le0⟩
          (by
            rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
              ⟨rb, wb, ws, wh, wn, wr, rw_, md, f1, f2, f3, f4, f5, f6, f7, f8, b1, b2, b3, b4, b5, hwm⟩
            refine ⟨rb, wb, ws, wh, wn, wr, rw_, md,
              (hun "reqbits" (by decide)).trans f1, (hun "wbits" (by decide)).trans f2,
              (hun "wsize" (by decide)).trans f3, (hun "whave" (by decide)).trans f4,
              (hun "wnext" (by decide)).trans f5, (hui "wrap" (by decide)).trans f6,
              (hui "reqwrap" (by decide)).trans f7, (hun "mode" (by decide)).trans f8, b1, b2, b3, b4, b5, ?_⟩
            cases hw : iw.win? with
            | none => rw [hw] at hwm; exact ⟨(hoth_st "window" (by decide)).trans hwm.1, hwm.2⟩
            | some wbid =>
              rw [hw] at hwm
              rcases hwm with ⟨c1, c2, hwf, wblk, hmwb, rest⟩
              have hne_wb_hb : wbid ≠ hb := fun heq => hhb_not_own (heq ▸ by simp [InflateWitness.ownedList, hw])
              have hne_wb_st : wbid ≠ iw.stBid := hiw.2.1 wbid hw
              have hwb_eq := heff.2.2.1 wbid (by simp [hmwb])
                (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_wb_hb hrb.symm) hne_wb_st id
              exact ⟨c1, c2, (hoth_st "window" (by decide)).trans hwf, wblk, hwb_eq.trans hmwb, rest⟩)
      exact ⟨rfl, sh'.libGlobalsOk hlib, .ptr sb soff, .ptr hb hoff, 0, rfl, rfl,
        Or.inr ⟨sb, soff, iw, hb, hoff, rfl, rfl, hiw, hiw', heff⟩⟩

noncomputable def inflateGetHeaderSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateGetHeader
      (InflateGetHeaderPre prog gEnv m0 os0) (InflateGetHeaderPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateMarkSpecs h userExt)
    inflateTU_fn_inflateGetHeader inflateGetHeaderAnn
    (InflateGetHeaderPre prog gEnv m0 os0) (InflateGetHeaderPost prog gEnv m0 os0)
    h.prog_fns_inflateGetHeader inflateGetHeaderAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateGetHeader] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, hp0, rfl, hpre_or⟩ ⟨hos, _, sp1, hp1, r, hargs1, _, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2; subst ha1 ha2 hos
      rcases hpost_or with hmu | ⟨sb, so, iw, hb, ho, rfl, rfl, hiw_m, _, heff⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hb0, ho0, hpt1, hpt2, hiw0, _, ⟨_, _, hblk0, hpt3, hhb0, _⟩, _⟩
        · cases hbad
        injection hpt1 with h1 h2; subst h1 h2; injection hpt2 with h3 h4; subst h3 h4; cases hpt3
        have hst_m := hiw_m.2.2.1
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw0.2.2.1
          obtain ⟨_, live⟩ := streamStateBlock_live h hst0
          simp [live]
        have hiw_eq : iw = iw0 := hiw_m.toPreReset.unique (hslot.inflateStateInv hsb_some hiw0).toPreReset
        subst iw
        obtain ⟨_, hstb0, _⟩ := hiw0.1
        refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, ?_⟩⟩
        · rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx; exact hslot.not_mem_of_some hhb0 hx
        · intro heq; rw [heq] at hx; exact hslot.not_mem_of_some hstb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, hp, r, hargs, hret, hdisj⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, hp, r, hargs, hret, hdisj.imp
        (fun hmu => ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩)
        (fun ⟨sb, so, iw, hb, ho, h1, h2, hiw, hiw', heff⟩ => by
          subst h1 h2
          exact ⟨sb, so, iw, hb, ho, rfl, rfl, hiw, InflateStateInv.congr_all_blocks hblks hiw', heff.post_ext hle hblks⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, hp, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, hp, rfl, hor.imp id fun ⟨sb, so, iw, hb, ho, h1, h2, hiw, htc_s, htc, hn1, hn2, hn3, hfr⟩ => by
        subst h1 h2
        rcases htc with ⟨_, _, hblk, hpt, hhb, hhp, hhin, hhal⟩; cases hpt
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw.2.2.1
          obtain ⟨_, live⟩ := streamStateBlock_live h hst0
          simp [live]
        exact ⟨sb, so, iw, hb, ho, rfl, rfl, hslot.inflateStateInv hsb_some hiw,
          hslot.typedCell htc_s,
          ⟨hb, ho, hblk, rfl, hslot.blocks_eq_of_some hhb, hhp, hhin, hhal⟩, hn1, hn2, hn3, hfr⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, sp0, hp0, rfl, hpre_or⟩ ⟨rfl, hlib_a, sp1, hp1, r, hargs1, hret, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2; subst ha1 ha2
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, hp0, r, rfl, hret, ?_⟩
      rcases hpost_or with hmu | ⟨sb, so, iw, hb, ho, rfl, rfl, hiw_m, hiw'_a, heff⟩
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hb0, ho0, hpt1, hpt2, hiw0, _, _, _, _, hn3, _⟩
        · cases hbad
        injection hpt1 with h1 h2; subst h1 h2; injection hpt2 with h3 h4; subst h3 h4
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw0.2.2.1
          obtain ⟨_, live⟩ := streamStateBlock_live h hst0
          simp [live]
        have hnot_sb : sb ∉ bs := fun hm => by rw [hslot.abs_clean sb hm] at hsb_some; cases hsb_some
        have hiw_eq : iw = iw0 := hiw_m.toPreReset.unique (hslot.inflateStateInv hsb_some hiw0).toPreReset
        subst iw
        exact Or.inr ⟨sb, so, iw0, hb, ho, rfl, rfl, hiw0,
          hslot.drop_inflateStateInv hstk hnot_sb hiw'_a, heff.post_drop hslot (fun _ _ h => False.elim h)⟩)
    (inflateGetHeader_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateGetHeader_contract`! -/
theorem inflateGetHeader_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateGetHeader_contract := by
  let fspec := inflateGetHeaderSpec h userExt
  refine vcCallSafeSpec_to_ContractSafe h.prog_fns_inflateGetHeader rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_inflateGetHeader rfl
    (fun p hp => by simp [inflateTU_fn_inflateGetHeader] at hp; rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    fspec.spec.toSafeSpec fspec.sym_eq fspec.variadic_eq fspec.retTy_eq (by dsimp only [CallSpec.toSafeSpec]; rw [fspec.paramTys_eq])
    (fun v owned m os args hInv hcp hawt _ _ => by
      obtain ⟨strm, head, rfl, _, _⟩ := argsWellTyped_2 hawt
      rcases hcp with ⟨hsa, hhd_or⟩
      dsimp only [CallSpec.toSafeSpec]; rw [fspec.pre_eq]
      refine ⟨hInv.toLibGlobalsOk, strm, head, rfl, ?_⟩
      rcases hsa with rfl | ⟨⟨sb, so, rfl, hhas⟩, htc_s, hdisj_s⟩
      · exact Or.inl rfl
      · rcases hhd_or with hbad | ⟨htc_h, hdisj_h, hpd_h⟩
        · cases hbad
        obtain ⟨hb, hoff, hblk, rfl, _⟩ := htc_h
        obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
        cases sw with
        | deflate _ | inflateBack _ => cases hk
        | inflate iw =>
          have hhb_not_own : hb ∉ iw.ownedList := fun hm => hdisj_h hb rfl (hsw_own hb hm)
          exact Or.inr ⟨sb, so, iw, hb, hoff, rfl, rfl, hsw_inv, htc_s,
            ⟨hb, hoff, hblk, rfl, ‹_›⟩, hhb_not_own, hpd_h,
            fun hm => hnot_sb (hsw_own sb hm), hfr⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hdo hmodStream hpo => ?_)
  obtain ⟨strm, head, rfl, _, _⟩ := argsWellTyped_2 hawt
  dsimp only [CallSpec.toSafeSpec] at hpo; rw [fspec.post_eq] at hpo
  rcases hpo with ⟨hos_eq, _, strm1, head1, r, hargs1, rfl, hpost_or⟩
  subst os'
  injection hargs1 with ha1 hrest; injection hrest with ha2; subst ha1 ha2
  rcases hpost_or with hmu | ⟨sb, so, iw, hb, ho, rfl, rfl, hiw, hiw', heff⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by simp [Zlib.Inflate.inflateGetHeader_contract],
      hInv.roExt (MemUnchanged.roExt hmu)⟩
  · rcases hcp with ⟨hsa, hhd_or⟩
    rcases hsa with hbad | ⟨⟨sb', so', hzp, hhas⟩, hcell, _⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2
    rcases hhd_or with hbad | ⟨⟨_, _, hblk, hpt_h, hhb, hhp, hh_in, _⟩, hdisj_h, hpd_h⟩
    · cases hbad
    cases hpt_h
    obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _, hsw_own, _⟩ := hInv.lookup_stream hhas
    cases sw with
    | deflate _ | inflateBack _ => cases hk
    | inflate iw0 =>
      have := hiw.toPreReset.unique hsw_inv.toPreReset; subst this
      have hne_hb_st : hb ≠ iw.stBid := fun heq => hdisj_h hb rfl
        (heq ▸ hsw_own iw.stBid (.head _))
      have hInv' : ZlibInv prog gEnv m0 os0 v owned m' os :=
        InflateAux.ZlibInv.mut_user_ranges
          (hmr_err := (errno_fp_single (mb := fun _ => False)
            (fun he => hdo (.ptr hb ho) (by simp) hb rfl (Or.inl he)) id).1)
          hInv heff
          (fun rg hrg => by simp at hrg; subst hrg; exact ⟨hblk, hhb, hhp⟩)
          (fun b ⟨rg, hrg, hrb⟩ => by simp at hrg; subst hrg; subst hrb; exact hdisj_h hb rfl)
          (fun key k hbk => by
            by_cases hit : TouchesBlock [(hb, ho.toInt.toNat, ho.toInt.toNat + 80)] key.1
            · obtain ⟨rg, hrg, hrb⟩ := hit
              simp only [List.mem_singleton] at hrg
              subst rg
              have hkb : key.1 = hb := hrb.symm
              have hms := hmodStream key k hbk (by simp [Zlib.Inflate.inflateGetHeader_contract, writes, PtrBlock, hkb])
              have hkey_eq : key = (sb, so) := by
                rcases hms.2 with harg | ⟨_, _, _, hmulti, _⟩
                · simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq] at harg
                  exact Prod.ext harg.1.symm harg.2.symm
                · exact False.elim (by simp [Zlib.Inflate.inflateGetHeader_contract] at hmulti)
              subst hkey_eq
              have hsb_hb : sb = hb := hkb
              subst hsb_hb
              have layout := zStreamLayoutOK_of_init h
              have headerLayout := gzHeaderLayoutOK_of_init h
              have objectSize : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := layout.sizeEq
              have headerSize : sizeofTy prog.tags (.structTy "gz_header_s") = 80 := headerLayout.sizeEq
              rw [headerSize, objectSize] at hpd_h
              simp [SeparatedSlices, Zlib.Spec.DisjointByteRanges] at hpd_h
              have pres : PreservesOutsideRange m m' sb ho 80 :=
                LocalEffect.to_preservesOutsideRange heff hne_hb_st id (by
                  rintro i ⟨rg, hrg, _, hlo, hhi⟩
                  simp only [List.mem_singleton] at hrg
                  subst rg
                  have h0 : 0 ≤ ho.toInt := (inBounds_iff.mp hh_in).1
                  dsimp at hlo hhi
                  omega)
              right
              intro fld member
              have found : ∃ fd, zStreamSchema.field? fld = some fd := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
              obtain ⟨fd, hfd⟩ := found
              exact pres.readField?_of_disjoint_cell layout rfl hfd hcell hpd_h
            · exact Or.inl hit)
          (fun b hmb => ⟨sb, so, iw, hhas, hiw, hiw', hmb⟩)
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [(hb, ho.toInt.toNat, ho.toInt.toNat + 80)], (fun b => b = iw.stBid), (fun _ => False), (fun _ => False),
        owned, v, LocalEffect.to_osLocalEffect heff,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | rfl | hf
          · simp at hrg; subst hrg; subst hrb
            exact Or.inr (Or.inr (Or.inl ⟨.ptr hb ho, .head _, rfl⟩))
          · exact Or.inl (hsw_own iw.stBid (.head _))
          · exact False.elim hf),
        (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
        by simp [Zlib.Inflate.inflateGetHeader_contract], hInv'⟩


/-! ## 2. `inflateCopy` (`ContractSafe`) -/

def InflateCopyPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ destPtr srcPtr, args = [destPtr, srcPtr] ∧
    (destPtr = .null ∨
     ∃ db doff, destPtr = .ptr db doff ∧
       TypedCell prog.tags m destPtr (.structTy "z_stream_s") ∧
       (m0.blocks db).isNone = true ∧ db ≠ os0.errnoBlk) ∧
    (srcPtr = .null ∨
     ∃ sb soff iw, srcPtr = .ptr sb soff ∧
       TypedCell prog.tags m srcPtr (.structTy "z_stream_s") ∧
       InflateStateInv prog.tags gEnv m srcPtr iw ∧
       sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList ∧
       (∀ db doff, destPtr = .ptr db doff → DisjointByteRanges db doff 112 sb soff 112 ∧ db ∉ iw.ownedList))

def InflateCopyPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ destPtr srcPtr r, args = [destPtr, srcPtr] ∧ ret = .int .i32 r ∧
    ((destPtr = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m') ∨
     (∃ db doff, destPtr = .ptr db doff ∧
       ((r.toInt = 0 ∧ ∃ iw_c,
           InflateStateInv prog.tags gEnv m' destPtr iw_c ∧
           (∀ b ∈ iw_c.ownedList, (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
             b ≠ os0.errnoBlk ∧ b ≠ db) ∧
           LocalEffect m m' os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
             (fun _ => False) (fun b => b ∈ iw_c.ownedList) (fun _ => False)) ∨
        (r.toInt ≠ 0 ∧
           LocalEffect m m' os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
             (fun _ => False) (fun _ => False) (fun _ => False)))))

private def inflateCopyAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateCopy.body

private theorem inflateCopyAnn_erase :
    inflateCopyAnn.erase = inflateTU_fn_inflateCopy.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateCopy.body

private theorem inflateCopy_dest_field_eq
    {tags : TypeEnv} {m1 m_mc2 : Mem} {db sb : BlockId} {doff soff : Int64}
    {dblk0 dblk1 sblk0 : Block} {bs_s : List MemByte} {fd : FieldDesc} {v : Val}
    (hok_s : StructLayoutOK tags zStreamSchema)
    (hsb1 : m1.blocks sb = some sblk0)
    (hdb_mc2 : m_mc2.blocks db = some dblk1)
    (hdin112 : Mem.inBounds dblk0 doff 112 = true)
    (hsin112 : Mem.inBounds sblk0 soff 112 = true)
    (hdal0 : Mem.isAligned dblk0 doff (alignofTy tags (.structTy "z_stream_s")) = true)
    (hwa_mc1 : BlockWrittenAt dblk0 dblk1 doff bs_s)
    (hbs_s_len : bs_s.length = 112)
    (hbs_s_at : ∀ i < 112, bs_s[i]? = some (sblk0.bytes (soff.toInt.toNat + i)))
    (hfd : zStreamSchema.field? fd.name = some fd)
    (hsz8 : fd.sz = 8)
    (hoff8 : fd.off % 8 = 0)
    (hin112 : fd.off + 8 ≤ 112)
    (hnot_arr : ∀ el sz, fd.ty.unqual ≠ .array el sz)
    (hrf : readField? tags m1 (.ptr sb soff) "z_stream_s" fd.name = some v) :
    readField? tags m_mc2 (.ptr db doff) "z_stream_s" fd.name = some v := by
  obtain ⟨hmem_fd, _⟩ := StructSchema.field?_mem hfd
  have hfl : fieldLayout? tags (.structTy "z_stream_s") fd.name = some (fd.off, fd.ty) :=
    hok_s.fieldLayoutSome fd hmem_fd
  have hty_sz : sizeofTy tags fd.ty = 8 := (hok_s.fieldSizeEq fd hmem_fd).trans hsz8
  unfold readField? at hrf ⊢
  rw [hfl] at hrf ⊢
  dsimp only [bind, Option.bind] at hrf ⊢
  have hlim_d := dblk0.sizeLt; rw [ptrDiffLimit_val] at hlim_d
  have hlim_s := sblk0.sizeLt; rw [ptrDiffLimit_val] at hlim_s
  obtain ⟨hd_ge0, hd_le⟩ := inBounds_iff.mp hdin112
  obtain ⟨hs_ge0, hs_le⟩ := inBounds_iff.mp hsin112
  have hdoff_i : (Int64.ofInt (doff.toInt + (fd.off : Int))).toInt = doff.toInt + (fd.off : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsoff_i : (Int64.ofInt (soff.toInt + (fd.off : Int))).toInt = soff.toInt + (fd.off : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hdal8 : Mem.isAligned dblk1 doff 8 = true := by
    have hal8 : alignofTy tags (.structTy "z_stream_s") = 8 := hok_s.alignEq
    rw [hal8] at hdal0
    obtain ⟨h1, h2, h3⟩ := isAligned_iff.mp hdal0
    exact isAligned_iff.mpr ⟨h1, h2, by rw [hwa_mc1.meta.2.2.2.2]; exact h3⟩
  exact readVal_congr_bytes_copy hsb1 hdb_mc2 hnot_arr
    (inBounds_iff.mpr ⟨by omega, by rw [hty_sz, hdoff_i, hwa_mc1.meta.1]; omega⟩)
    (fun al hdiv8 ha1 => by
      have hpos := (isAligned_iff.mp ha1).2.1
      obtain ⟨_, _, hd_mod8⟩ := isAligned_iff.mp hdal8
      rw [isAligned_iff, hdoff_i]
      have h1' : (doff.toInt + (fd.off : Int)).toNat = doff.toInt.toNat + fd.off := by omega
      have hm1 : (dblk1.baseAddr.toNat + doff.toInt.toNat) % al = 0 := by
        rw [← Nat.mod_mod_of_dvd _ hdiv8, hd_mod8]; exact Nat.zero_mod _
      have hm2 : fd.off % al = 0 := by
        rw [← Nat.mod_mod_of_dvd _ hdiv8, hoff8]; exact Nat.zero_mod _
      refine ⟨by omega, hpos, ?_⟩
      rw [h1', ← Nat.add_assoc, Nat.add_mod, hm1, hm2]; exact Nat.zero_mod _)
    (fun i hi => by
      rw [hty_sz] at hi
      have hdn : (Int64.ofInt (doff.toInt + (fd.off : Int))).toInt.toNat + i = doff.toInt.toNat + (fd.off + i) := by omega
      have hsn : (Int64.ofInt (soff.toInt + (fd.off : Int))).toInt.toNat + i = soff.toInt.toNat + (fd.off + i) := by omega
      rw [hdn, hsn]
      have hw := hwa_mc1.written (fd.off + i) (by rw [hbs_s_len]; omega)
      have hbs := hbs_s_at (fd.off + i) (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at hbs; injection hbs with h; rw [← h]; exact hw)
    hrf

private theorem inflateCopy_state_bytes_eq
    {tags : TypeEnv} {m_mc2 m_cd' m_wcp m_fin : Mem} {cBid : BlockId}
    {cBlk1 cBlk2 cBlk_cd cBlk_f stblk0 : Block} {bs_st : List MemByte}
    (hok_i : StructLayoutOK tags inflateStateSchema)
    (hc_mc2 : m_mc2.blocks cBid = some cBlk2)
    (hc_cd : m_cd'.blocks cBid = some cBlk_cd)
    (hc_wcp_cd : m_wcp.blocks cBid = some cBlk_cd)
    (hc_f : m_fin.blocks cBid = some cBlk_f)
    (hbu_cd : BytesOutside m_mc2 m_cd' cBid 0 inflateStateSchema ["next", "distcode", "lencode", "strm"])
    (hbu_fin : BytesOutside m_wcp m_fin cBid 0 inflateStateSchema ["window"])
    (hwa_mc2 : BlockWrittenAt cBlk1 cBlk2 0 bs_st)
    (hbs_st_len : bs_st.length = 8328)
    (hbs_st_at : ∀ i < 8328, bs_st[i]? = some (stblk0.bytes i)) :
    ∀ i < 8328,
      ((8 ≤ i ∧ i < 88) ∨ (96 ≤ i ∧ i < 120) ∨ (136 ≤ i ∧ i < 160) ∨ 168 ≤ i) →
      cBlk_f.bytes i = stblk0.bytes i := by
  intro i hi hrng
  have h0n : (0 : Int64).toInt.toNat = 0 := by decide
  have hnot_f : ¬ ∃ f, f.name ∈ (["window"] : List String) ∧ f ∈ inflateStateSchema.fields ∧
      (0 : Int64).toInt.toNat + f.off ≤ i ∧ i < (0 : Int64).toInt.toNat + f.off + f.sz := by
    rintro ⟨f, hfw, hfm, hlo, hhi⟩; simp at hfw
    have hfeq := hok_i.field?_of_mem hfm; rw [hfw] at hfeq
    have hfd : inflateStateSchema.field? "window" = some ⟨"window", 88, .ptr (.int .u8), 8, 8⟩ := by zlib_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with h; subst h; rw [h0n, Nat.zero_add] at hlo hhi; dsimp only at hlo hhi; omega
  have hnot_cd : ¬ ∃ f, f.name ∈ (["next", "distcode", "lencode", "strm"] : List String) ∧ f ∈ inflateStateSchema.fields ∧
      (0 : Int64).toInt.toNat + f.off ≤ i ∧ i < (0 : Int64).toInt.toNat + f.off + f.sz := by
    rintro ⟨f, hfw, hfm, hlo, hhi⟩
    have hfeq := hok_i.field?_of_mem hfm
    rw [h0n, Nat.zero_add] at hlo hhi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfw
    rcases hfw with hfw | hfw | hfw | hfw <;> rw [hfw] at hfeq
    · have hfd : inflateStateSchema.field? "next" = some ⟨"next", 160, .ptr codeCTy, 8, 8⟩ := by zlib_schema_field_tac
      rw [hfd] at hfeq; injection hfeq with h; subst h; dsimp only at hlo hhi; omega
    · have hfd : inflateStateSchema.field? "distcode" = some ⟨"distcode", 128, .ptr codeConstTy, 8, 8⟩ := by zlib_schema_field_tac
      rw [hfd] at hfeq; injection hfeq with h; subst h; dsimp only at hlo hhi; omega
    · have hfd : inflateStateSchema.field? "lencode" = some ⟨"lencode", 120, .ptr codeConstTy, 8, 8⟩ := by zlib_schema_field_tac
      rw [hfd] at hfeq; injection hfeq with h; subst h; dsimp only at hlo hhi; omega
    · have hfd : inflateStateSchema.field? "strm" = some ⟨"strm", 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), 8, 8⟩ := by zlib_schema_field_tac
      rw [hfd] at hfeq; injection hfeq with h; subst h; dsimp only at hlo hhi; omega
  rw [hbu_fin hc_wcp_cd hc_f i hnot_f, hbu_cd hc_mc2 hc_cd i hnot_cd]
  have hw := hwa_mc2.written i (by rw [hbs_st_len]; exact hi)
  rw [h0n, Nat.zero_add] at hw
  have hbs := hbs_st_at i hi; rw [List.getElem?_eq_getElem (by omega)] at hbs
  injection hbs with h; rw [← h]; exact hw

private noncomputable def inflateCopySpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert
        (Zlib.Proof.SpecEnv.insert
          (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
            (inflateStateCheckSpec h userExt).spec)
          (zcallocCallSpec h.base))
        (zcfreeCallSpec h.base))
      (memsetSpec h.prog_fns_memset (zlibExt_memset_iff userExt)))
    (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt))

private theorem sane_byte1_zero {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    (hok_i : StructLayoutOK tags inflateStateSchema)
    (hb : m.blocks b = some blk)
    (hsane : readIntField? tags m (.ptr b 0) "inflate_state" "sane" = some 1) :
    blk.bytes 8313 = .byte 0 := by
  obtain ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema hok_i rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "sane" = some ⟨"sane", 8312, .int .i32, 4, 4⟩) rfl hsane
  have h8312 : Int64.ofInt ((0 : Int64).toInt + (8312 : Nat)) = 8312 := by decide
  rw [h8312] at hrv
  unfold Sem.readVal Mem.readBytes at hrv
  simp only [CTy.unqual, CTy.intKind?, hb, bind, Option.bind, guard] at hrv
  cases hal : Mem.isAligned blk 8312 IntKind.i32.align
  · simp [hal] at hrv
  cases hin : Mem.inBounds blk 8312 IntKind.i32.bytes
  · simp [hal, hin] at hrv
  have h8312n : (8312 : Int64).toInt.toNat = 8312 := by decide
  simp only [hal, hin, ↓reduceIte, h8312n] at hrv
  have hfn4 : List.map (fun i => blk.bytes (8312 + i)) (List.range IntKind.i32.bytes) =
      [blk.bytes 8312, blk.bytes 8313, blk.bytes 8314, blk.bytes 8315] := rfl
  rw [hfn4] at hrv
  dsimp only [bind, Option.bind, pure, Pure.pure] at hrv
  have hgd4 : (guard ([blk.bytes 8312, blk.bytes 8313, blk.bytes 8314, blk.bytes 8315].length == IntKind.i32.bytes) : Option Unit) = some () := rfl
  unfold Mem.decodeInt at hrv
  rw [hgd4] at hrv
  dsimp only [bind, Option.bind, pure, Pure.pure] at hrv
  cases hb0 : blk.bytes 8312 with
  | byte u0 =>
    cases hb1 : blk.bytes 8313 with
    | byte u1 =>
      cases hb2 : blk.bytes 8314 with
      | byte u2 =>
        cases hb3 : blk.bytes 8315 with
        | byte u3 =>
          rw [hb0, hb1, hb2, hb3] at hrv
          dsimp only [Mem.decodeInt.go] at hrv
          simp only [Option.some.injEq] at hrv
          injection hrv with _ hbv
          have hu1 : u1 = 0 := by
            have htest : ∀ k < 8, u1.toNat.testBit k = false := by
              intro k hk
              have hk_lt : 8 + k < 32 := by omega
              have hbit := congrArg (fun x => Nat.testBit x (8 + k)) (congrArg BitVec.toNat hbv)
              simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, hk_lt, decide_true,
                Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft,
                show 8 ≤ 8 + k by omega, Nat.add_sub_cancel_left] at hbit
              have hrhs : Nat.testBit (BitVec.ofInt 32 1).toNat (8 + k) = false := by
                rw [show (BitVec.ofInt 32 1).toNat = 1 % 2 ^ 1 by decide, Nat.testBit_mod_two_pow]
                simp [show ¬ (8 + k < 1) by omega]
              rw [hrhs] at hbit
              revert hbit; cases u1.toNat.testBit k <;> simp
            have hu1_lt : u1.toNat < 2 ^ 8 := u1.toBitVec.isLt
            have hu1_nat : u1.toNat = 0 := by
              apply Nat.eq_of_testBit_eq; intro k
              rw [Nat.zero_testBit, ← Nat.mod_eq_of_lt hu1_lt, Nat.testBit_mod_two_pow]
              rcases Nat.lt_or_ge k 8 with hk8 | hk8
              · simp only [hk8, decide_true, Bool.true_and]; exact htest k hk8
              · simp [show ¬ (k < 8) by omega]
            exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hu1_nat)
          subst hu1; rfl
        | _ => rw [hb0, hb1, hb2, hb3] at hrv; cases hrv
      | _ => rw [hb0, hb1, hb2] at hrv; cases hrv
    | _ => rw [hb0, hb1] at hrv; cases hrv
  | _ => rw [hb0] at hrv; cases hrv

/-- Transfer full `InflateStateInv` from `(sb, iw)` to a freshly copied `(db, iw_c)` after `inflateCopy`. -/
private theorem InflateStateInv.of_copy
    {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {sb db : BlockId} {soff doff : Int64}
    {iw iw_c : InflateWitness} {stblk cblk : Block}
    (hok_i : StructLayoutOK tags inflateStateSchema)
    (hcomp_i : StructSchemaComplete tags inflateStateSchema)
    (hiw : InflateStateInv tags gEnv m (.ptr sb soff) iw)
    (hst0 : m.blocks iw.stBid = some stblk)
    (hst_c : HeapRwBlock m' iw_c.stBid 8328 8)
    (hcblk : m'.blocks iw_c.stBid = some cblk)
    (hc_ba8 : cblk.baseAddr.toNat % 8 = 0)
    (hdisj_c : ∀ wb, iw_c.win? = some wb → wb ≠ iw_c.stBid)
    (hdest_st : readField? tags m' (.ptr db doff) "z_stream_s" "state" = some (.ptr iw_c.stBid 0))
    (hdest_3 : ∀ fld ∈ (["zalloc", "zfree", "opaque"] : List String),
      readField? tags m' (.ptr db doff) "z_stream_s" fld =
        readField? tags m (.ptr sb soff) "z_stream_s" fld)
    (hcopy_strm : readField? tags m' (.ptr iw_c.stBid 0) "inflate_state" "strm" = some (.ptr db doff))
    (hcopy_bytes : ∀ i < 8328,
      ((8 ≤ i ∧ i < 88) ∨ (96 ≤ i ∧ i < 120) ∨ (136 ≤ i ∧ i < 160) ∨ 168 ≤ i) →
      cblk.bytes i = stblk.bytes i)
    (hcopy_next : ∀ nextIdx : Nat, nextIdx ≤ 1732 →
      readField? tags m (.ptr iw.stBid 0) "inflate_state" "next" =
        some (.ptr iw.stBid (Int64.ofNat (1384 + 4 * nextIdx))) →
      readField? tags m' (.ptr iw_c.stBid 0) "inflate_state" "next" =
        some (.ptr iw_c.stBid (Int64.ofNat (1384 + 4 * nextIdx))))
    (hcopy_cd_int : ∀ doff_d : Nat, doff_d ≤ 1732 →
      readField? tags m (.ptr iw.stBid 0) "inflate_state" "lencode" = some (.ptr iw.stBid 1384) →
      readField? tags m (.ptr iw.stBid 0) "inflate_state" "distcode" =
        some (.ptr iw.stBid (Int64.ofNat (1384 + 4 * doff_d))) →
      readField? tags m' (.ptr iw_c.stBid 0) "inflate_state" "lencode" = some (.ptr iw_c.stBid 1384) ∧
      readField? tags m' (.ptr iw_c.stBid 0) "inflate_state" "distcode" =
        some (.ptr iw_c.stBid (Int64.ofNat (1384 + 4 * doff_d))))
    (hcopy_cd_fix : ∀ blf blklf bdf blkdf,
      gEnv.lookup "lenfix" = some (blf, codeConstTy.array (some 512)) →
      m.blocks blf = some blklf → blklf.kind = .global → blklf.perm = .ro →
      readField? tags m (.ptr iw.stBid 0) "inflate_state" "lencode" = some (.ptr blf 0) →
      gEnv.lookup "distfix" = some (bdf, codeConstTy.array (some 32)) →
      m.blocks bdf = some blkdf → blkdf.kind = .global → blkdf.perm = .ro →
      readField? tags m (.ptr iw.stBid 0) "inflate_state" "distcode" = some (.ptr bdf 0) →
      readField? tags m' (.ptr iw_c.stBid 0) "inflate_state" "lencode" = some (.ptr blf 0) ∧
      readField? tags m' (.ptr iw_c.stBid 0) "inflate_state" "distcode" = some (.ptr bdf 0))
    (hcopy_win : match iw.win?, iw_c.win? with
      | none, none => readField? tags m' (.ptr iw_c.stBid 0) "inflate_state" "window" = some .null
      | some wb0, some wb1 =>
        readField? tags m' (.ptr iw_c.stBid 0) "inflate_state" "window" = some (.ptr wb1 0) ∧
        ∀ wbits whave wblk0,
          readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "wbits" = some wbits →
          readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "whave" = some whave →
          m.blocks wb0 = some wblk0 →
          ∃ wblk1, m'.blocks wb1 = some wblk1 ∧ wblk1.kind = .heap ∧ wblk1.perm = .rw ∧
            2 ^ wbits ≤ wblk1.size ∧ 1 ≤ wblk1.align ∧
            (∀ j < whave, wblk1.bytes j = wblk0.bytes j)
      | _, _ => False)
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b) :
    InflateStateInv tags gEnv m' (.ptr db doff) iw_c := by
  have hc_sz : 8328 ≤ cblk.size := by obtain ⟨c', hc', _, _, hsz, _⟩ := hst_c; rw [hcblk] at hc'; cases hc'; exact hsz
  have hst_ba8 : stblk.baseAddr.toNat % 8 = 0 := by
    have hst_s := hiw.2.2.2.2.2.2.1
    unfold readField? Sem.readVal at hst_s
    have hfl_s := hok_i.fieldLayoutSome ⟨"strm", 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), 8, 8⟩
      (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "strm" = some _)).1
    dsimp only [inflateStateSchema] at hfl_s
    rw [hfl_s] at hst_s; simp only [bind, Option.bind, CTy.unqual, hst0, guard] at hst_s
    (try rw [show Int64.ofInt ((0 : Int64).toInt + 0) = 0 by decide] at hst_s)
    cases ha0 : Mem.isAligned stblk 0 8
    · simp [ha0] at hst_s
    · have h0i : (0 : Int64).toInt = 0 := by decide
      rw [isAligned_iff, h0i] at ha0; omega
  have hcopy_fld : ∀ fld v,
      fld ∉ (["strm", "window", "lencode", "distcode", "next", "lens", "work", "codes"] : List String) →
      readField? tags m (.ptr iw.stBid 0) "inflate_state" fld = some v →
      readField? tags m' (.ptr iw_c.stBid 0) "inflate_state" fld = some v := by
    intro fld v hnf hrd
    unfold readField? at hrd ⊢
    cases hfl : fieldLayout? tags (.structTy "inflate_state") fld with
    | none => simp [hfl] at hrd
    | some p =>
      rw [hfl] at hrd; dsimp only [bind, Option.bind] at hrd ⊢
      obtain ⟨fd, hfd_mem, hfd_name, hfd_off, hfd_ty⟩ := hcomp_i fld p.1 p.2 hfl
      have hfd_sz : sizeofTy tags p.2 = fd.sz := by rw [← hfd_ty]; exact hok_i.fieldSizeEq fd hfd_mem
      have hfd_in : fd.off + fd.sz ≤ 8328 := by have := hok_i.fieldInBounds fd hfd_mem; simpa [inflateStateSchema] using this
      have hlim := cblk.sizeLt; rw [ptrDiffLimit_val] at hlim
      have h0 : (0 : Int64).toInt = 0 := by decide
      have hoff_i : (Int64.ofInt ((0 : Int64).toInt + (p.1 : Int))).toInt = (fd.off : Int) := by
        rw [h0, Int.zero_add, hfd_off]; exact int64_ofInt_toInt (by omega) (by omega)
      have hoff_n : (Int64.ofInt ((0 : Int64).toInt + (p.1 : Int))).toInt.toNat = fd.off := by omega
      have hnot_arr : ∀ el sz, p.2.unqual ≠ .array el sz := by
        intro el sz hbad
        have hmem_l : fd ∈ inflateStateSchema.fields := hfd_mem
        simp only [inflateStateSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem_l
        rcases hmem_l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hnf (by subst hfd_name; decide) | (rw [← hfd_ty] at hbad; cases hbad)
      have hfd_rng : ∀ i < fd.sz, (8 ≤ fd.off + i ∧ fd.off + i < 88) ∨ (96 ≤ fd.off + i ∧ fd.off + i < 120) ∨
          (136 ≤ fd.off + i ∧ fd.off + i < 160) ∨ 168 ≤ fd.off + i := by
        intro i hi
        have hmem_l : fd ∈ inflateStateSchema.fields := hfd_mem
        simp only [inflateStateSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem_l
        rcases hmem_l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact False.elim (hnf (by subst hfd_name; decide)) | (dsimp only at *; omega)
      have hal_c : ∀ al, al ∣ 8 → Mem.isAligned stblk (Int64.ofInt ((0 : Int64).toInt + (p.1 : Int))) al = true →
          Mem.isAligned cblk (Int64.ofInt ((0 : Int64).toInt + (p.1 : Int))) al = true := by
        intro al hdiv8 ha1
        unfold Mem.isAligned at ha1 ⊢
        rw [hoff_i] at ha1 ⊢
        have hba_s : stblk.baseAddr.toNat % al = 0 := by
          rw [← Nat.mod_mod_of_dvd _ hdiv8, hst_ba8]; exact Nat.zero_mod _
        have hba_c : cblk.baseAddr.toNat % al = 0 := by
          rw [← Nat.mod_mod_of_dvd _ hdiv8, hc_ba8]; exact Nat.zero_mod _
        have heq_mod : (cblk.baseAddr.toNat + (fd.off : Int).toNat) % al =
            (stblk.baseAddr.toNat + (fd.off : Int).toNat) % al := by
          rw [Nat.add_mod, hba_c, Nat.add_mod stblk.baseAddr.toNat, hba_s]
        rwa [heq_mod]
      exact readVal_congr_bytes_copy hst0 hcblk hnot_arr
        (inBounds_iff.mpr ⟨by omega, by rw [hfd_sz, hoff_i]; omega⟩) hal_c
        (fun i hi => by rw [hoff_n]; rw [hfd_sz] at hi; exact hcopy_bytes (fd.off + i) (by omega) (hfd_rng i hi)) hrd
  have hcopy_nat : ∀ fld n, fld ∉ (["strm", "window", "lencode", "distcode", "next", "lens", "work", "codes"] : List String) →
      readNatField? tags m (.ptr iw.stBid 0) "inflate_state" fld = some n →
      readNatField? tags m' (.ptr iw_c.stBid 0) "inflate_state" fld = some n := by
    intro fld n hnf h; unfold readNatField? at h ⊢
    cases hf : readField? tags m (.ptr iw.stBid 0) "inflate_state" fld with
    | none => simp [hf] at h
    | some v => rw [hf] at h; rw [hcopy_fld fld v hnf hf]; exact h
  have hcopy_int : ∀ fld z, fld ∉ (["strm", "window", "lencode", "distcode", "next", "lens", "work", "codes"] : List String) →
      readIntField? tags m (.ptr iw.stBid 0) "inflate_state" fld = some z →
      readIntField? tags m' (.ptr iw_c.stBid 0) "inflate_state" fld = some z := by
    intro fld z hnf h; unfold readIntField? at h ⊢
    cases hf : readField? tags m (.ptr iw.stBid 0) "inflate_state" fld with
    | none => simp [hf] at h
    | some v => rw [hf] at h; rw [hcopy_fld fld v hnf hf]; exact h
  rcases hiw with ⟨_, _, _, hs_za, hs_zf, hs_op, _, ⟨mode0, hmode0, hmlo, hmhi⟩,
    ⟨la0, hla0⟩, ⟨wr0, hwr0, hwr1, hwr2, hwr3⟩, ⟨rw0, hrw0, hrw1, hrw2, hrw3⟩,
    ⟨hd0, hhd0⟩, ⟨fl0, hfl0⟩, ⟨dm0, hdm0⟩, ⟨ck0, hck0⟩, ⟨to0, hto0⟩,
    ⟨head0, hhead0, hhead_ok⟩, hwin0, hrest0, ⟨nidx, hnidx_le, hnext0⟩, ⟨lc0, dc0, hlc0, hdc0, hcd_disj⟩, hmodes0⟩
  rcases hrest0 with ⟨ho, bi, le, off, ex, lb, db_, nc, nl, nd, hv, sn, bk, was,
    r0, r1, hbi_le, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, hsn1, r12, hbk1, hbk2, r13⟩
  refine ⟨hst_c, hdisj_c, hdest_st,
    (hdest_3 "zalloc" (by decide)).trans hs_za,
    (hdest_3 "zfree" (by decide)).trans hs_zf,
    by simpa [hdest_3 "opaque" (by decide)] using hs_op,
    hcopy_strm,
    ⟨mode0, hcopy_nat "mode" mode0 (by decide) hmode0, hmlo, hmhi.1,
      fun h => hcopy_int "last" 0 (by decide) (hmhi.2 h)⟩,
    ⟨la0, hcopy_int "last" la0 (by decide) hla0⟩,
    ⟨wr0, hcopy_int "wrap" wr0 (by decide) hwr0, hwr1, hwr2, hwr3⟩,
    ⟨rw0, hcopy_int "reqwrap" rw0 (by decide) hrw0, hrw1, hrw2, hrw3⟩,
    ⟨hd0, hcopy_int "havedict" hd0 (by decide) hhd0⟩,
    ⟨fl0, hcopy_int "flags" fl0 (by decide) hfl0⟩,
    ⟨dm0, hcopy_nat "dmax" dm0 (by decide) hdm0⟩,
    ⟨ck0, hcopy_nat "check" ck0 (by decide) hck0⟩,
    ⟨to0, hcopy_nat "total" to0 (by decide) hto0⟩,
    ⟨head0, hcopy_fld "head" head0 (by decide) hhead0, hhead_ok⟩,
    ?_,
    ⟨ho, bi, le, off, ex, lb, db_, nc, nl, nd, hv, sn, bk, was,
      hcopy_nat "hold" ho (by decide) r0, hcopy_nat "bits" bi (by decide) r1, hbi_le,
      hcopy_nat "length" le (by decide) r2, hcopy_nat "offset" off (by decide) r3,
      hcopy_nat "extra" ex (by decide) r4, hcopy_nat "lenbits" lb (by decide) r5,
      hcopy_nat "distbits" db_ (by decide) r6, hcopy_nat "ncode" nc (by decide) r7,
      hcopy_nat "nlen" nl (by decide) r8, hcopy_nat "ndist" nd (by decide) r9,
      hcopy_nat "have" hv (by decide) r10, hcopy_int "sane" sn (by decide) r11, hsn1,
      hcopy_int "back" bk (by decide) r12, hbk1, hbk2, hcopy_nat "was" was (by decide) r13⟩,
    ⟨nidx, hnidx_le, hcopy_next nidx hnidx_le hnext0⟩,
    ?_, ?_⟩
  · rcases hwin0 with ⟨rb, wb, ws, wh, wn, wr, rw_, md, f1, f2, f3, f4, f5, f6, f7, f8, b1, b2, b3, b4, b5, hwm⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rw_, md,
      hcopy_nat "reqbits" rb (by decide) f1, hcopy_nat "wbits" wb (by decide) f2,
      hcopy_nat "wsize" ws (by decide) f3, hcopy_nat "whave" wh (by decide) f4,
      hcopy_nat "wnext" wn (by decide) f5, hcopy_int "wrap" wr (by decide) f6,
      hcopy_int "reqwrap" rw_ (by decide) f7, hcopy_nat "mode" md (by decide) f8,
      b1, b2, b3, b4, b5, ?_⟩
    cases hw0 : iw.win? <;> cases hw1 : iw_c.win? <;> simp only [hw0, hw1] at hwm hcopy_win ⊢
    · exact ⟨hcopy_win, hwm.2⟩
    · rcases hwm with ⟨c1, c2, _, wblk0, hmwb0, _, _, _, _, hrest_w⟩
      obtain ⟨wblk1, hmwb1, hwk1, hwp1, hwsz1, hwal1, hwb_eq⟩ := hcopy_win.2 wb wh wblk0 f2 f4 hmwb0
      exact ⟨c1, c2, hcopy_win.1, wblk1, hmwb1, hwk1, hwp1, hwsz1, hwal1,
        hrest_w.imp id fun ⟨q1, q2, q3, q4, q5⟩ => ⟨q1, q2, q3, q4, fun j hj => by rw [hwb_eq j hj]; exact q5 j hj⟩⟩
  · rcases hcd_disj with ⟨rfl, doff_d, rfl, hdoff_le⟩ | ⟨blf, blklf, bdf, blkdf, g1, g2, g3, g4, rfl, g5, g6, g7, g8, rfl⟩
    · obtain ⟨hlc', hdc'⟩ := hcopy_cd_int doff_d hdoff_le hlc0 hdc0
      exact ⟨.ptr iw_c.stBid 1384, .ptr iw_c.stBid (Int64.ofNat (1384 + 4 * doff_d)), hlc', hdc',
        Or.inl ⟨rfl, doff_d, rfl, hdoff_le⟩⟩
    · obtain ⟨hlc', hdc'⟩ := hcopy_cd_fix blf blklf bdf blkdf g1 g2 g3 g4 hlc0 g5 g6 g7 g8 hdc0
      exact ⟨.ptr blf 0, .ptr bdf 0, hlc', hdc',
        Or.inr ⟨blf, blklf, bdf, blkdf, g1, (hroG blf blklf g2 g3 g4).trans g2, g3, g4, rfl,
          g5, (hroG bdf blkdf g6 g7 g8).trans g6, g7, g8, rfl⟩⟩
  · intro m_cur hm_cur
    have hmc_eq : m_cur = mode0 := Option.some.inj (hm_cur.symm.trans (hcopy_nat "mode" mode0 (by decide) hmode0))
    subst m_cur
    have hst_8313 : stblk.bytes 8313 = .byte 0 := sane_byte1_zero hok_i hst0 (hsn1 ▸ r11)
    have hct_copy : ∀ p p' root count isDist, CodeTableValid tags m p root count isDist →
        ((p = .ptr iw.stBid 1384 ∧ p' = .ptr iw_c.stBid 1384) ∨
         (∃ doff_d, p = .ptr iw.stBid (Int64.ofNat (1384 + 4 * doff_d)) ∧
           p' = .ptr iw_c.stBid (Int64.ofNat (1384 + 4 * doff_d)) ∧ doff_d ≤ 1732) ∨
         (p' = p ∧ ∃ bg blkg, p = .ptr bg 0 ∧ m.blocks bg = some blkg ∧ blkg.kind = .global ∧ blkg.perm = .ro)) →
        CodeTableValid tags m' p' root count isDist := by
      intro p p' root count isDist hct hp_rel
      rcases hp_rel with ⟨rfl, rfl⟩ | ⟨doff_d, rfl, rfl, hdoff_le⟩ | ⟨rfl, bg, blkg, rfl, hbg, hgk, hgp⟩
      · rcases hct with ⟨hr1, hr2, hc1, hc2, b_ct, off_ct, blk_ct, hpt_ct, hblk_ct, hin, hal, hrest⟩
        injection hpt_ct with hb_ct hoff_ct; subst b_ct off_ct
        rw [hst0] at hblk_ct; injection hblk_ct with hblk_eq; subst blk_ct
        have h1384 : (1384 : Int64).toInt = 1384 := by decide
        have hsz_in := (inBounds_iff.mp hin).2
        refine codeTableValid_transfer ⟨hr1, hr2, hc1, hc2, iw.stBid, 1384, stblk, rfl, hst0, hin, hal, hrest⟩
          hst0 hcblk (inBounds_iff.mpr ⟨by omega, by rw [h1384]; omega⟩)
          (by rw [isAligned_iff, h1384]; exact ⟨by decide, by decide, by omega⟩)
          (fun j hj => by
            have h1384n : (1384 : Int64).toInt.toNat = 1384 := by decide
            rw [h1384n]; exact hcopy_bytes (1384 + j) (by omega) (Or.inr (Or.inr (Or.inr (by omega)))))
      · rcases hct with ⟨hr1, hr2, hc1, hc2, b_ct, off_ct, blk_ct, hpt_ct, hblk_ct, hin, hal, hrest⟩
        injection hpt_ct with hb_ct hoff_ct; subst b_ct off_ct
        rw [hst0] at hblk_ct; injection hblk_ct with hblk_eq; subst blk_ct
        have hlim := cblk.sizeLt; rw [ptrDiffLimit_val] at hlim
        have hoff_i : (Int64.ofNat (1384 + 4 * doff_d)).toInt = ((1384 + 4 * doff_d : Nat) : Int) := by
          change (Int64.ofInt ((1384 + 4 * doff_d : Nat) : Int)).toInt = _; exact int64_ofInt_toInt (by omega) (by omega)
        have hoff_n : (Int64.ofNat (1384 + 4 * doff_d)).toInt.toNat = 1384 + 4 * doff_d := by omega
        have hdoff_cnt : doff_d + count ≤ 1732 := by
          refine Nat.le_of_not_lt fun hgt => ?_
          let idx : Nat := 1732 - doff_d
          obtain ⟨_, bits_s, _, _, hbits_rv, _, _, hbits_lt, _, hslot_v⟩ := hrest idx (by omega)
          have hidx_addr : Int64.ofInt ((Int64.ofNat (1384 + 4 * doff_d)).toInt + 4 * (idx : Int) + 1) = 8313 := by
            rw [hoff_i]
            have heq_i : ((1384 + 4 * doff_d : Nat) : Int) + 4 * (idx : Int) + 1 = 8313 := by omega
            rw [heq_i]; rfl
          rw [hidx_addr] at hbits_rv
          unfold Sem.readVal Mem.readBytes at hbits_rv
          simp only [CTy.unqual, CTy.intKind?, hst0, bind, Option.bind, guard] at hbits_rv
          cases hal_b : Mem.isAligned stblk 8313 IntKind.u8.align
          · simp [hal_b] at hbits_rv
          cases hin_b : Mem.inBounds stblk 8313 IntKind.u8.bytes
          · simp [hal_b, hin_b] at hbits_rv
          have h8313n : (8313 : Int64).toInt.toNat = 8313 := by decide
          simp only [hal_b, hin_b, ↓reduceIte, h8313n] at hbits_rv
          have hfn1 : List.map (fun i => stblk.bytes (8313 + i)) (List.range IntKind.u8.bytes) = [stblk.bytes 8313] := rfl
          dsimp only [IntKind.bits, bind, Option.bind, pure, Pure.pure] at hbits_rv
          rw [hfn1, hst_8313, decodeInt_u8_byte] at hbits_rv
          simp only [Option.some.injEq] at hbits_rv
          injection hbits_rv with _ hbv_heq
          have hbv0 : (0 : UInt8).toBitVec = BitVec.ofNat 8 bits_s := hbv_heq
          have h0_eq : 0 = bits_s := by
            have := congrArg BitVec.toNat hbv0
            simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt] using this
          have := hslot_v.1; omega
        refine codeTableValid_transfer ⟨hr1, hr2, hc1, hc2, iw.stBid, Int64.ofNat (1384 + 4 * doff_d), stblk, rfl, hst0, hin, hal, hrest⟩
          hst0 hcblk (inBounds_iff.mpr ⟨by omega, by rw [hoff_i]; omega⟩)
          (by rw [isAligned_iff, hoff_i]; exact ⟨by omega, by decide, by omega⟩)
          (fun j hj => by rw [hoff_n]; exact hcopy_bytes (1384 + 4 * doff_d + j) (by omega) (Or.inr (Or.inr (Or.inr (by omega)))))
      · exact CodeTableValid.congr_block rfl (hroG bg blkg hbg hgk hgp) hct
    have hlens_copy : ∀ (offN : Nat) (v : BitVec 16), 168 ≤ offN → offN + 2 ≤ 8328 → offN % 2 = 0 →
        Sem.readVal tags m iw.stBid (Int64.ofNat offN) (.int .u16) = some (.int .u16 v) →
        Sem.readVal tags m' iw_c.stBid (Int64.ofNat offN) (.int .u16) = some (.int .u16 v) := by
      intro offN v hlo hhi heven hrd
      have hlim := cblk.sizeLt; rw [ptrDiffLimit_val] at hlim
      have hoff_i : (Int64.ofNat offN).toInt = (offN : Int) := by
        change (Int64.ofInt (offN : Int)).toInt = _; exact int64_ofInt_toInt (by omega) (by omega)
      refine readVal_int_congr_bytes hst0 hcblk
        (inBounds_iff.mpr ⟨by omega, by rw [sizeofTy_int, hoff_i]; dsimp only [IntKind.bytes, IntKind.bits]; omega⟩)
        (by rw [isAligned_iff, alignofTy_int, hoff_i]; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; exact ⟨by omega, by decide, by omega⟩)
        (fun j hj => by
          rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
          have hn : (Int64.ofNat offN).toInt.toNat = offN := by omega
          rw [hn]; exact hcopy_bytes (offN + j) (by omega) (Or.inr (Or.inr (Or.inr (by omega))))) hrd
    refine ⟨fun hm97 => ?_, fun hm98 => ?_, fun hm99 => ?_⟩
    · obtain ⟨nc0, nl0, nd0, hv0, hnc, hnl, hnd, hhv, b1, b2, b3, b4, b5, b6, hord⟩ := (hmodes0 mode0 hmode0).1 hm97
      refine ⟨nc0, nl0, nd0, hv0, hcopy_nat "ncode" nc0 (by decide) hnc, hcopy_nat "nlen" nl0 (by decide) hnl,
        hcopy_nat "ndist" nd0 (by decide) hnd, hcopy_nat "have" hv0 (by decide) hhv, b1, b2, b3, b4, b5, b6, fun j hj => ?_⟩
      obtain ⟨v, hrv, hvle⟩ := hord j hj
      have hj19 : j < 19 := by omega
      have hord19 : ∀ k < 19, inflateOrder[k]?.getD 0 ≤ 18 := by decide
      have hidx_le := hord19 j hj19
      exact ⟨v, hlens_copy _ v (by omega) (by omega) (by omega) hrv, hvle⟩
    · obtain ⟨nl0, nd0, hv0, lb0, cnt0, hnl, hnd, hhv, hlb, b1, b2, b3, b4, b5, b6, hct, hcle, hdc98, hlen⟩ :=
        (hmodes0 mode0 hmode0).2.1 hm98
      refine ⟨nl0, nd0, hv0, lb0, cnt0, hcopy_nat "nlen" nl0 (by decide) hnl, hcopy_nat "ndist" nd0 (by decide) hnd,
        hcopy_nat "have" hv0 (by decide) hhv, hcopy_nat "lenbits" lb0 (by decide) hlb, b1, b2, b3, b4, b5, b6,
        hct_copy _ _ lb0 cnt0 false hct (Or.inl ⟨rfl, rfl⟩), hcle, ?_, fun i hi => ?_⟩
      · rcases hcd_disj with ⟨rfl, doff_d, rfl, hdoff_le⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _, _, _, _, rfl⟩
        · rw [hdc0] at hdc98; injection hdc98 with h98; injection h98 with _ h98
          rw [(hcopy_cd_int doff_d hdoff_le hlc0 hdc0).2, h98]
        · rw [hdc0] at hdc98; injection hdc98 with h98; injection h98 with _ h98
          exact absurd h98 (by decide)
      obtain ⟨v, hrv, hvle⟩ := hlen i hi
      exact ⟨v, hlens_copy _ v (by omega) (by omega) (by omega) hrv, hvle⟩
    · obtain ⟨lc1, dc1, lb0, db0, le0, off0, ex0, was0, back0,
        hlc1, hdc1, hlb, hdb, hle, hoff, hex, hwas, hback,
        blb, bdb, ⟨lcnt, hctl, hcl_le⟩, ⟨dcnt, hctd, hdlay⟩, m1, m2, m3, m4⟩ := (hmodes0 mode0 hmode0).2.2 hm99
      rw [hlc0] at hlc1; injection hlc1 with heql; subst heql
      rw [hdc0] at hdc1; injection hdc1 with heqd; subst heqd
      rcases hcd_disj with ⟨rfl, doff_d, rfl, hdoff_le⟩ | ⟨blf, blklf, bdf, blkdf, g1, g2, g3, g4, rfl, g5, g6, g7, g8, rfl⟩
      · obtain ⟨hlc', hdc'⟩ := hcopy_cd_int doff_d hdoff_le hlc0 hdc0
        exact ⟨.ptr iw_c.stBid 1384, .ptr iw_c.stBid (Int64.ofNat (1384 + 4 * doff_d)), lb0, db0, le0, off0, ex0, was0, back0,
          hlc', hdc', hcopy_nat "lenbits" lb0 (by decide) hlb, hcopy_nat "distbits" db0 (by decide) hdb,
          hcopy_nat "length" le0 (by decide) hle, hcopy_nat "offset" off0 (by decide) hoff,
          hcopy_nat "extra" ex0 (by decide) hex, hcopy_nat "was" was0 (by decide) hwas,
          hcopy_int "back" back0 (by decide) hback,
          blb, bdb, ⟨lcnt, hct_copy _ _ lb0 lcnt false hctl (Or.inl ⟨rfl, rfl⟩), fun _ => hcl_le rfl⟩,
          ⟨dcnt, hct_copy _ _ db0 dcnt true hctd (Or.inr (Or.inl ⟨doff_d, rfl, rfl, hdoff_le⟩)),
            fun doff hd he => hdlay doff hd (by injection he with _ h; rw [h])⟩, m1, m2, m3, m4⟩
      · obtain ⟨hlc', hdc'⟩ := hcopy_cd_fix blf blklf bdf blkdf g1 g2 g3 g4 hlc0 g5 g6 g7 g8 hdc0
        have hne_lf : blf ≠ iw_c.stBid := by
          intro heq; subst heq; obtain ⟨_, hc, hck, _⟩ := hst_c
          have := (hroG iw_c.stBid blklf g2 g3 g4).trans g2; rw [this] at hc; cases hc; rw [g3] at hck; cases hck
        exact ⟨.ptr blf 0, .ptr bdf 0, lb0, db0, le0, off0, ex0, was0, back0,
          hlc', hdc', hcopy_nat "lenbits" lb0 (by decide) hlb, hcopy_nat "distbits" db0 (by decide) hdb,
          hcopy_nat "length" le0 (by decide) hle, hcopy_nat "offset" off0 (by decide) hoff,
          hcopy_nat "extra" ex0 (by decide) hex, hcopy_nat "was" was0 (by decide) hwas,
          hcopy_int "back" back0 (by decide) hback,
          blb, bdb, ⟨lcnt, hct_copy _ _ lb0 lcnt false hctl (Or.inr (Or.inr ⟨rfl, blf, blklf, rfl, g2, g3, g4⟩)),
            fun hbad => by injection hbad with h; exact absurd h hne_lf⟩,
          ⟨dcnt, hct_copy _ _ db0 dcnt true hctd (Or.inr (Or.inr ⟨rfl, bdf, blkdf, rfl, g6, g7, g8⟩)),
            fun doff hd he => by injection he with _ h; exact absurd h (codes_off_ne_zero hd)⟩, m1, m2, m3, m4⟩

theorem inflateCopy_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateCopySpecs h userExt)
      inflateTU_fn_inflateCopy inflateCopyAnn
      (InflateCopyPre prog gEnv m0 os0) (InflateCopyPost prog gEnv m0 os0) := by
  let fchk_f := inflateStateCheckSpec h userExt
  let fchk := fchk_f.spec
  let fzca : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcallocCallSpec h.base
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  let fms : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memsetSpec h.prog_fns_memset (zlibExt_memset_iff userExt)
  let fmc : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)
  have hsym_chk : fchk.sym = "inflateStateCheck" := fchk_f.sym_eq
  have hctr_mc : (inflateCopySpecs h userExt).toContracts "memcpy" = some fmc.toCallContract := by
    dsimp only [inflateCopySpecs]; rw [SpecEnv.toContracts_apply, ← (show fmc.sym = "memcpy" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_ms : (inflateCopySpecs h userExt).toContracts "memset" = some fms.toCallContract := by
    dsimp only [inflateCopySpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by show "memset" ≠ fmc.sym; rw [show fmc.sym = "memcpy" from rfl]; decide),
        ← (show fms.sym = "memset" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zcf : (inflateCopySpecs h userExt).toContracts "zcfree" = some fzcf.toCallContract := by
    dsimp only [inflateCopySpecs]
    rw [SpecEnv.toContracts_apply,
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcfree" ≠ fmc.sym; rw [show fmc.sym = "memcpy" from rfl]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcfree" ≠ fms.sym; rw [show fms.sym = "memset" from rfl]; decide),
        ← (show fzcf.sym = "zcfree" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_zca : (inflateCopySpecs h userExt).toContracts "zcalloc" = some fzca.toCallContract := by
    dsimp only [inflateCopySpecs]
    rw [SpecEnv.toContracts_apply,
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ fmc.sym; rw [show fmc.sym = "memcpy" from rfl]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ fms.sym; rw [show fms.sym = "memset" from rfl]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ fzcf.sym; rw [show fzcf.sym = "zcfree" from rfl]; decide),
        ← (show fzca.sym = "zcalloc" from rfl), Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (inflateCopySpecs h userExt).toContracts "inflateStateCheck" = some fchk.toCallContract := by
    dsimp only [inflateCopySpecs]
    rw [SpecEnv.toContracts_apply,
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "inflateStateCheck" ≠ fmc.sym; rw [show fmc.sym = "memcpy" from rfl]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "inflateStateCheck" ≠ fms.sym; rw [show fms.sym = "memset" from rfl]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "inflateStateCheck" ≠ fzcf.sym; rw [show fzcf.sym = "zcfree" from rfl]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by show "inflateStateCheck" ≠ fzca.sym; rw [show fzca.sym = "zcalloc" from rfl]; decide),
        ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hok_s := zStreamLayoutOK_of_init h
  have hok_i := inflateStateLayoutOK_of_init h
  have hcomp_s := zStreamSchemaComplete_of_init h
  have hcomp_i := inflateStateSchemaComplete_of_init h
  have hsz_zs_raw : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := hok_s.sizeEq
  have hsz_zs : sizeofTy prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) = 112 := by
    rw [← sizeofTy_unqual]; exact hok_s.sizeEq
  have hsz_is : sizeofTy prog.tags (.structTy "inflate_state") = 8328 := hok_i.sizeEq
  have hsz_code : sizeofTy prog.tags codeCTy = 4 := by
    have h1 := (hok_i.fieldSizesAligns ⟨"codes", 1384, .array codeCTy (some 1732), 6928, 2⟩
      (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "codes" = some _)).1).1
    simp only [sizeofTy, sizeofAux] at h1 ⊢; omega
  have hsz_ccode : sizeofTy prog.tags codeConstTy = 4 := by
    rw [← sizeofTy_unqual, show codeConstTy.unqual = codeCTy.unqual from rfl, sizeofTy_unqual]; exact hsz_code
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, destPtr, srcPtr, rfl, hdest_or, hsrc_or⟩
  -- Unfold declarations: `state`, `copy`, `window`
  dsimp only [inflateTU_fn_inflateCopy, inflateCopyAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  -- 1. `if (dest == Z_NULL) return Z_STREAM_ERROR;`
  rcases hdest_or with rfl | ⟨db, doff, rfl, htc_d, hm0_db, hdb_ne_err⟩
  · vc_steps
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    vc_steps
    exact ⟨⟨by decide, by decide⟩, rfl, hlib, .null, srcPtr, BitVec.ofInt 32 (-2), rfl, rfl,
      Or.inl ⟨rfl, by decide, MemBlocksUnchanged.refl m⟩⟩
  · vc_steps
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    -- 2. `if (inflateStateCheck(source)) { dest->state = Z_NULL; return Z_STREAM_ERROR; }`
    have hec_chk : Sem.enumConst? prog.tags "inflateStateCheck" = none := by
      rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
    have hgz_chk : List.lookup "inflateStateCheck" gEnv = none :=
      h.base.gEnv_lookup_none "inflateStateCheck" (by decide)
    rw [hgz_chk, hec_chk, h.prog_fnProtos_inflateStateCheck]; dsimp only
    rw [show Option.map CallSpec.toCallContract (inflateCopySpecs h userExt "inflateStateCheck") =
      (inflateCopySpecs h userExt).toContracts "inflateStateCheck" from rfl, hctr_chk]
    dsimp only [CallSpec.toCallContract]
    refine ⟨fchk_f.sym_eq.symm, fchk_f.retTy_eq.symm, by rw [fchk_f.paramTys_eq]; rfl, fchk_f.variadic_eq.symm, ?_⟩
    vc_steps
    rcases hsrc_or with rfl | ⟨sb, soff, iw, rfl, htc_s, hiw, hsb_not_own, hfresh, hdest_disj⟩
    · have hco : Sem.coerceCallArgs m fchk.paramTys fchk.variadic
          [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
        rw [fchk_f.paramTys_eq, fchk_f.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
      rw [hco]; dsimp only; rw [fchk_f.pre_eq]
      refine ⟨nofun, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
      intro rv m1 os1 hpo1
      rw [fchk_f.post_eq] at hpo1
      rcases hpo1 with ⟨hmu1, hos1, hlib1, _, hargs1, hres1⟩
      subst os1; injection hargs1 with ha; subst ha
      rcases hres1 with ⟨_, rfl⟩ | ⟨⟨_, hbad⟩, _⟩
      · vc_steps
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        have sh_d := SymHeap1.init (os := os) (typedCell_to_structAt_zStream h (typedCell_congr_blocks (fun b => hmu1.2 b) htc_d))
        (try vc_step); symheap_write; vc_steps
        symheap_write_null1 sh_d , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
        rename_i _ sh_d
        vc_steps
        have heff_err : LocalEffect m sh_d.mem os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
            (fun _ => False) (fun _ => False) (fun _ => False) :=
          (le_widen (LocalEffect.of_roExt (MemUnchanged.roExt hmu1)) (fun _ h => by cases h)).trans_same sh_d.eff
        exact ⟨⟨by decide, by decide⟩, rfl, sh_d.libGlobalsOk hlib1, .ptr db doff, .null, BitVec.ofInt 32 (-2), rfl, rfl,
          Or.inr ⟨db, doff, rfl, Or.inr ⟨by decide, heff_err⟩⟩⟩
      · exfalso; have := hbad.2.2.1; simp [readField?] at this
    · obtain ⟨hdisj_ds, hdb_not_own⟩ := hdest_disj db doff rfl
      have hco : Sem.coerceCallArgs m fchk.paramTys fchk.variadic
          [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] =
          some [.ptr sb soff] := by
        rw [fchk_f.paramTys_eq, fchk_f.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
      rw [hco]; dsimp only; rw [fchk_f.pre_eq]
      refine ⟨nofun, ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw⟩⟩, ?_⟩
      intro rv m1 os1 hpo1
      rw [fchk_f.post_eq] at hpo1
      rcases hpo1 with ⟨hmu1, hos1, hlib1, _, hargs1, hres1⟩
      subst os1; injection hargs1 with ha; subst ha
      rcases hres1 with ⟨hbad, _⟩ | ⟨_, rfl⟩
      · cases hbad
      vc_steps
      refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
      have hro1 := MemUnchanged.roExt hmu1
      have hiw1 := InflateStateInv.congr_all_blocks (fun b => hmu1.2 b) hiw
      have htc_d1 := typedCell_congr_blocks (fun b => hmu1.2 b) htc_d
      have htc_s1 := typedCell_congr_blocks (fun b => hmu1.2 b) htc_s
      obtain ⟨op0, hs_op1, hop_ok⟩ := hiw1.2.2.2.2.2.1
      have hs_st1 := hiw1.2.2.1
      have hs_za1 := hiw1.2.2.2.1
      have hs_zf1 := hiw1.2.2.2.2.1
      -- 3. `state = (struct inflate_state FAR *)source->state;`
      vc_step; try rw [vcExprR_cast_mk]
      refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide) hs_st1 ?_
      dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
        vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, Sem.assignOpToBin?, vcBindVal]
      simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by decide, by first | trivial | rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
      rintro _ rfl
      -- 4. `copy = ZALLOC(source, 1, sizeof(struct inflate_state));`
      vc_step
      dsimp only [vcDiscardAssignVarCont, Sem.assignOpToBin?]
      rw [vcExprR_cast_mk, vcExprR_call_mk]
      unfold vcExprR; unfold vcExprR; unfold vcExprR
      rw [vcExprR_arrow_paren]
      refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide) hs_za1 ?_
      dsimp only [CTy.decay, CTy.unqual]
      change match (inflateCopySpecs h userExt).toContracts "zcalloc" with | none => False | some spec => _
      rw [hctr_zca]; dsimp only [CallSpec.toCallContract]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      unfold vcCallArgs; rw [vcExprR_arrow_paren]
      refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide) hs_op1 ?_
      vc_steps; rw [hsz_is]
      have hco_zca1 : Sem.coerceCallArgs m1 fzca.paramTys fzca.variadic
          [(op0, .ptr .void), (.int .i32 1, .int .i32), (.int .u64 8328, .int .u64)] =
          some [op0, .int .u32 1, .int .u32 8328] := by
        have hp : fzca.paramTys = [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
        have hv : fzca.variadic = false := rfl
        rw [hp, hv]
        rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
          (simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]; try decide)
      erw [hco_zca1]; dsimp only
      refine ⟨⟨op0, 1, 8328, rfl, hop_ok⟩, ?_⟩
      rintro rv_c m_c os_c ⟨hos_c, hca1⟩
      subst os_c
      rcases hca1 with ⟨rfl, hro_c, hblks_c⟩ |
        ⟨cBid, cBlk0, rfl, hc_none1, hc_ge1, hnext_c, hc_some, hc_k, hc_p, hc_sz, hc_al, hc_ba16, _, _, hoth_c⟩
      · vc_steps; refine ⟨Or.inl rfl, ?_⟩; (try vc_bind); vc_steps
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        have sh_d := SymHeap1.init (os := os) (typedCell_to_structAt_zStream h (typedCell_congr_blocks hblks_c htc_d1))
        (try vc_unfold_to_loop); symheap_write; vc_steps
        symheap_write_null1 sh_d , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
        rename_i _ sh_d
        vc_steps
        have heff_oom : LocalEffect m sh_d.mem os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
            (fun _ => False) (fun _ => False) (fun _ => False) :=
          (le_widen (LocalEffect.of_roExt (hro1.trans hro_c)) (fun _ h => by cases h)).trans_same sh_d.eff
        exact ⟨⟨by decide, by decide⟩, rfl, sh_d.libGlobalsOk (hlib1.roExt hro_c), .ptr db doff, .ptr sb soff, BitVec.ofInt 32 (-4), rfl, rfl,
          Or.inr ⟨db, doff, rfl, Or.inr ⟨by decide, heff_oom⟩⟩⟩
      · vc_steps; refine ⟨Or.inr ⟨cBid, 0, rfl⟩, ?_⟩
        refine ⟨nofun, fun _ => ?_⟩
        have hc_sz8328 : 8328 ≤ cBlk0.size := by rw [hc_sz]; decide
        have hc_al8 : 8 ≤ cBlk0.align := by omega
        have hc_none_m : m.blocks cBid = none := m.fresh cBid (Nat.le_trans hmu1.1 hc_ge1)
        obtain ⟨hc_none_m0_b, hc_ne_err⟩ := m0_fresh_of_m_none_copy hlib hc_none_m
        have hc_ne_db : cBid ≠ db := fun heq => by subst heq; rcases htc_d with ⟨_, _, _, hp, hdb, _⟩; cases hp; rw [hdb] at hc_none_m; cases hc_none_m
        have hc_ne_sb : cBid ≠ sb := fun heq => by subst heq; rcases htc_s with ⟨_, _, _, hp, hsb, _⟩; cases hp; rw [hsb] at hc_none_m; cases hc_none_m
        have hc_ne_st : cBid ≠ iw.stBid := fun heq => by subst heq; obtain ⟨_, hst, _⟩ := hiw.1; rw [hst] at hc_none_m; cases hc_none_m
        -- 5. `zmemzero(copy, sizeof(struct inflate_state));`
        rw [h.base.gEnv_lookup_none "memset" (by decide),
            (show Sem.enumConst? prog.tags "memset" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
            h.prog_fnProtos_memset]; dsimp only
        change match (inflateCopySpecs h userExt).toContracts "memset" with | none => False | some spec => _
        rw [hctr_ms]; dsimp only [CallSpec.toCallContract]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        rw [hsz_is]
        have hco_ms : Sem.coerceCallArgs m_c fms.paramTys fms.variadic
            [(.ptr cBid 0, .ptr (.structTy "inflate_state")), (.int .i32 0, .int .i32), (.int .u64 8328, .int .u64)] =
            some [.ptr cBid 0, .int .i32 0, .int .u64 8328] := by
          have hp : fms.paramTys = [.ptr .void, .int .i32, .int .u64] := rfl
          have hv : fms.variadic = false := rfl
          rw [hp, hv]; simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]; try decide
        erw [hco_ms]; dsimp only
        refine ⟨⟨cBid, 0, 0, 8328, rfl, validWritableRange_iff.mpr ⟨cBlk0, hc_some, hc_p, by
          have h1 : (0 : Int64).toInt = 0 := by decide
          have h2 : (0 : Int64).toInt.toNat + (8328 : BitVec 64).toNat = 8328 := by decide
          rw [inBounds_iff, h2, h1]; exact ⟨by omega, hc_sz8328⟩⟩⟩, ?_⟩
        rintro rv_ms m_ms os_ms ⟨bd_ms, od_ms, c_ms, n_ms, hargs_ms, _, hos_ms, hnext_ms, hoth_ms, hwr_ms⟩
        subst os_ms
        injection hargs_ms with ha1 ha23; injection ha1 with hbd hod; subst hbd hod
        injection ha23 with ha2 ha3; injection ha2 with _ hc; subst hc
        injection ha3 with ha3'; injection ha3' with _ hn; subst hn
        obtain ⟨cBlk1, hc_ms, hwa_ms⟩ := hwr_ms cBlk0 hc_some
        have hms_oth_m1 : ∀ x, x ≠ cBid → m_ms.blocks x = m1.blocks x := fun x hx => (hoth_ms x hx).trans (hoth_c x hx)
        have hle_m_ms : m.nextBlock ≤ m_ms.nextBlock :=
          Nat.le_trans hmu1.1 (Nat.le_trans (Nat.le_trans hc_ge1 (by rw [hnext_c]; exact Nat.le_succ cBid)) hnext_ms)
        -- 6. `window = Z_NULL; if (state->window != Z_NULL) { ... }`
        unfold vcDiscardAssignStepCont
        dsimp only [Sem.assignOpToBin?, vcCast, RegEnv.set]
        rw [show vcPureCast? (.ptr (.int .u8)) (.int .i32 0) = some .null by decide,
            show ("window" == "window") = true by decide]
        dsimp only [↓reduceIte, vcBindVal]
        refine ⟨rfl, by first | exact Or.inl rfl | exact Or.inl trivial, ?_⟩
        try refine ⟨nofun, ?_⟩
        rcases hiw1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
          ⟨_, wbits0, wsize0, whave0, wnext0, _, _, _, _, hwbits0_f, hwsize0_f, hwhave0_f, _, _, _, _, _, _, _, _, _, hwin_m0⟩
        let winVal0 : Val := match iw.win? with | none => .null | some wb => .ptr wb 0
        have hwin0_f : readField? prog.tags m_ms (.ptr iw.stBid 0) "inflate_state" "window" = some winVal0 := by
          rw [readField?_congr_block prog.tags (hms_oth_m1 iw.stBid hc_ne_st.symm)]
          cases hw : iw.win? with
          | none => simp only [winVal0, hw] at hwin_m0 ⊢; exact hwin_m0.1
          | some wb => simp only [winVal0, hw] at hwin_m0 ⊢; exact hwin_m0.2.2.1
        let P_win : SymState → Prop := fun s' =>
          s'.stack = [] ∧ s'.os = os ∧
          ∃ (winV : Val) (cWin? : Option BlockId),
            s'.regs = [("window", winV, .ptr (.int .u8)),
              ("copy", .ptr cBid 0, .ptr (.structTy "inflate_state")),
              ("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
              ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
              ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] ∧
            m_ms.nextBlock ≤ s'.mem.nextBlock ∧
            s'.mem.blocks cBid = some cBlk1 ∧
            (∀ x, x ≠ cBid → (∀ wb1, cWin? = some wb1 → x ≠ wb1) → s'.mem.blocks x = m1.blocks x) ∧
            match iw.win?, cWin? with
            | none, none => winV = .null
            | some wb0, some wb1 =>
              winV = .ptr wb1 0 ∧ m.nextBlock ≤ wb1 ∧ wb1 ≠ cBid ∧ wb1 ≠ db ∧ wb1 ≠ sb ∧ wb1 ≠ iw.stBid ∧ wb1 ≠ wb0 ∧
              (m.blocks wb1).isNone = true ∧ (m0.blocks wb1).isNone = true ∧ wb1 ≠ os0.errnoBlk ∧
              ∃ wblk1, s'.mem.blocks wb1 = some wblk1 ∧ wblk1.kind = .heap ∧ wblk1.perm = .rw ∧
                2 ^ wbits0 ≤ wblk1.size ∧ 1 ≤ wblk1.align
            | _, _ => False
        refine vcStmtListGen_if_join P_win ?_ ?_
        · rw [vcExprR_binary_mk]
          refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
            (by zlib_schema_field_tac) (by decide) hwin0_f ?_
          cases hw_opt : iw.win? with
          | none =>
            have : winVal0 = .null := by simp [winVal0, hw_opt]
            rw [this]; vc_steps
            refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
            exact ⟨rfl, rfl, .null, none, rfl, Nat.le_refl _, hc_ms, fun x hx _ => hms_oth_m1 x hx, by simp [hw_opt]⟩
          | some wb0 =>
            have : winVal0 = .ptr wb0 0 := by simp [winVal0, hw_opt]
            rw [this]; vc_steps
            refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
            try dsimp only [kJoinOf]
            rw [hw_opt] at hwin_m0
            rcases hwin_m0 with ⟨hwbits_lo, hwbits_hi, _, wblk0, hmwb0, _, _, hwsz0_le, _, _⟩
            vc_step
            rw [vcExprR_arrow_paren]
            refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hms_oth_m1 sb hc_ne_sb.symm)).trans hs_za1) ?_
            dsimp only [CTy.decay, CTy.unqual]
            change match (inflateCopySpecs h userExt).toContracts "zcalloc" with | none => False | some spec => _
            rw [hctr_zca]; dsimp only [CallSpec.toCallContract]
            refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            unfold vcCallArgs; rw [vcExprR_arrow_paren]
            refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hms_oth_m1 sb hc_ne_sb.symm)).trans hs_op1) ?_
            unfold vcCallArgs; repeat rw [vcExprR_paren_mk]
            rw [vcExprR_binary_mk]; vc_step
            obtain ⟨_, hwbits_rf⟩ := readField?_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl
              ((readNatField?_congr_block prog.tags (hms_oth_m1 iw.stBid hc_ne_st.symm)).trans hwbits0_f)
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) hwbits_rf ?_
            have hwbits_bv_nat : (BitVec.ofNat IntKind.u32.bits wbits0).toNat = wbits0 := by
              simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wbits0 < 2 ^ 32)]
            vc_steps
            refine ⟨⟨by rw [hwbits_bv_nat]; omega, by rw [hwbits_bv_nat]; omega⟩, ?_⟩
            vc_steps
            (try rw [show sizeofTy prog.tags (.int .u8) = 1 by rw [sizeofTy_int]; decide])
            simp only [hwbits_bv_nat, Int.toNat_natCast]
            have hpow_le : 2 ^ wbits0 ≤ 32768 := Nat.le_trans (Nat.pow_le_pow_right (by decide) hwbits_hi) (by decide)
            have hco_zca2 : Sem.coerceCallArgs m_ms fzca.paramTys fzca.variadic
                [(op0, .ptr .void),
                 (.int .u32 (BitVec.ofInt IntKind.u32.bits 1 <<< wbits0), .int .u32),
                 (.int .u64 (BitVec.ofNat IntKind.u64.bits 1), .int .u64)] =
                some [op0, .int .u32 (BitVec.ofInt IntKind.u32.bits 1 <<< wbits0), .int .u32 1] := by
              have hp : fzca.paramTys = [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
              have hv : fzca.variadic = false := rfl
              rw [hp, hv]
              rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
                (simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
                  IntKind.signed, IntKind.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat]; try decide)
            erw [hco_zca2]; dsimp only
            refine ⟨⟨op0, _, 1, rfl, hop_ok⟩, ?_⟩
            rintro rv_w m_w os_w ⟨hos_w, hca2⟩
            subst os_w
            rcases hca2 with ⟨rfl, hro_w, hblks_w⟩ |
              ⟨wb1, wblk1, rfl, hwb1_none, hwb1_ge, hnext_w, hwb1_some, hwb1_k, hwb1_p, hwb1_sz, hwb1_al, _, _, _, hoth_w⟩
            · vc_steps; refine ⟨Or.inl rfl, ?_⟩; (try vc_bind); vc_steps
              refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
              rw [vcExprR_arrow_paren]
              refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
                (by zlib_schema_field_tac) (by decide)
                ((readField?_congr_block prog.tags ((hblks_w sb).trans (hms_oth_m1 sb hc_ne_sb.symm))).trans hs_zf1) ?_
              dsimp only [CTy.decay, CTy.unqual]
              change match (inflateCopySpecs h userExt).toContracts "zcfree" with | none => False | some spec => _
              rw [hctr_zcf]; dsimp only [CallSpec.toCallContract]
              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
              unfold vcCallArgs; rw [vcExprR_arrow_paren]
              refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
                (by zlib_schema_field_tac) (by decide)
                ((readField?_congr_block prog.tags ((hblks_w sb).trans (hms_oth_m1 sb hc_ne_sb.symm))).trans hs_op1) ?_
              unfold vcCallArgs; vc_steps
              have hco_zcf : Sem.coerceCallArgs m_w fzcf.paramTys fzcf.variadic
                  [(op0, .ptr .void), (.ptr cBid 0, .typedef "voidpf" (.ptr .void))] = some [op0, .ptr cBid 0] := by
                have hp : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
                have hv : fzcf.variadic = false := rfl
                rw [hp, hv]
                rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
                  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
              erw [hco_zcf]; dsimp only
              refine ⟨⟨op0, .ptr cBid 0, rfl, hop_ok, Or.inr ⟨cBid, cBlk1, rfl, (hblks_w cBid).trans hc_ms, hwa_ms.meta.2.2.2.1.trans hc_k⟩⟩, ?_⟩
              rintro rv_f m_f os_f ⟨hos_f, _, hcf_post⟩
              subst os_f
              rcases hcf_post with ⟨hbad, _⟩ | ⟨cBid', _, hpeq, _, _, hnext_f, hnone_f, hoth_f⟩
              · cases hbad
              injection hpeq with h1 _; subst h1
              have hm_f_eq_m : ∀ b, m_f.blocks b = m.blocks b := by
                intro b; by_cases hbc : b = cBid
                · subst hbc; rw [hnone_f, hc_none_m]
                · exact (hoth_f b hbc).trans ((hblks_w b).trans ((hms_oth_m1 b hbc).trans (hmu1.2 b)))
              have sh_d := SymHeap1.init (os := os) (typedCell_to_structAt_zStream h (typedCell_congr_blocks hm_f_eq_m htc_d))
              (try vc_unfold_to_loop); symheap_write; vc_steps
              symheap_write_null1 sh_d , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
              rename_i _ sh_d
              vc_steps
              have hro_mf : ROExt m m_f :=
                ⟨Nat.le_trans hle_m_ms (Nat.le_trans hro_w.1 hnext_f), fun b _ => hm_f_eq_m b,
                 fun b blk hge hs => by exfalso; rw [hm_f_eq_m b, m.fresh b hge] at hs; cases hs⟩
              have heff_oom2 : LocalEffect m sh_d.mem os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
                  (fun _ => False) (fun _ => False) (fun _ => False) :=
                (le_widen (LocalEffect.of_roExt hro_mf) (fun _ h => by cases h)).trans_same sh_d.eff
              exact ⟨⟨by decide, by decide⟩, rfl, sh_d.libGlobalsOk (hlib.roExt hro_mf), .ptr db doff, .ptr sb soff, BitVec.ofInt 32 (-4), rfl, rfl,
                Or.inr ⟨db, doff, rfl, Or.inr ⟨by decide, heff_oom2⟩⟩⟩
            · vc_steps; refine ⟨Or.inr ⟨wb1, 0, rfl⟩, ?_⟩; (try vc_bind); vc_steps
              refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
              try dsimp only [SymState.exitBlock]
              have hwb1_ge_m : m.nextBlock ≤ wb1 := Nat.le_trans hle_m_ms hwb1_ge
              have hwb1_none_m : m.blocks wb1 = none := m.fresh wb1 hwb1_ge_m
              obtain ⟨hwb1_none_m0_b, hwb1_ne_err⟩ := m0_fresh_of_m_none_copy hlib hwb1_none_m
              have hwb1_ne_c : wb1 ≠ cBid := fun heq => by subst heq; rw [hc_ms] at hwb1_none; cases hwb1_none
              have hwb1_ne_db : wb1 ≠ db := fun heq => by subst heq; rcases htc_d with ⟨_, _, _, hp, hdb, _⟩; cases hp; rw [hdb] at hwb1_none_m; cases hwb1_none_m
              have hwb1_ne_sb : wb1 ≠ sb := fun heq => by subst heq; rcases htc_s with ⟨_, _, _, hp, hsb, _⟩; cases hp; rw [hsb] at hwb1_none_m; cases hwb1_none_m
              have hwb1_ne_st : wb1 ≠ iw.stBid := fun heq => by subst heq; obtain ⟨_, hst, _⟩ := hiw.1; rw [hst] at hwb1_none_m; cases hwb1_none_m
              have hwb1_ne_wb0 : wb1 ≠ wb0 := fun heq => by subst heq; obtain ⟨_, hwb, _⟩ := hiw.owned_heap wb1 (by simp [InflateWitness.ownedList, hw_opt]); rw [hwb] at hwb1_none_m; cases hwb1_none_m
              have hwb1_sz_eq : wblk1.size = 2 ^ wbits0 :=
                hwb1_sz.trans (by
                  change ((1 : BitVec 32) <<< wbits0).toNat * (1 : BitVec 32).toNat % 2 ^ 32 = 2 ^ wbits0
                  rw [BitVec.toNat_shiftLeft, show (1 : BitVec 32).toNat = 1 from rfl, Nat.shiftLeft_eq,
                      Nat.one_mul, Nat.mul_one, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
              have hwb1_sz2 : 2 ^ wbits0 ≤ wblk1.size := Nat.le_of_eq hwb1_sz_eq.symm
              dsimp only [P_win]; rw [hw_opt]
              exact ⟨rfl, rfl, .ptr wb1 0, some wb1, rfl,
                Nat.le_trans hwb1_ge (by rw [hnext_w]; exact Nat.le_succ wb1),
                (hoth_w cBid hwb1_ne_c.symm).trans hc_ms,
                fun x hx1 hx2 => (hoth_w x (hx2 wb1 rfl)).trans (hms_oth_m1 x hx1),
                rfl, hwb1_ge_m, hwb1_ne_c, hwb1_ne_db, hwb1_ne_sb, hwb1_ne_st, hwb1_ne_wb0,
                by simp [hwb1_none_m], hwb1_none_m0_b, hwb1_ne_err,
                wblk1, hwb1_some, hwb1_k, hwb1_p, hwb1_sz2, by omega⟩
        · rintro ⟨regs_w, stk_w, m_w, os_w⟩ ⟨hstk_w, hos_w, winV, cWin?, hregs_w, hnext_w, hc_w, hoth_w_m1, hwin_rel⟩
          dsimp only at hstk_w hos_w hregs_w hnext_w hc_w hoth_w_m1 hwin_rel
          subst regs_w stk_w os_w
          let iw_c : InflateWitness := ⟨cBid, cWin?⟩
          have hdisj_c : ∀ wb, iw_c.win? = some wb → wb ≠ iw_c.stBid := by
            intro wb hw; dsimp only [iw_c] at hw ⊢
            cases hw0 : iw.win? <;> simp only [hw0, hw] at hwin_rel
            exact hwin_rel.2.2.1
          have hnot_in_cWin : ∀ x, (x = db ∨ x = sb ∨ x = iw.stBid) → ∀ wb1, cWin? = some wb1 → x ≠ wb1 := by
            intro x hx wb1 hwb1; cases hw0 : iw.win? <;> simp only [hw0, hwb1] at hwin_rel
            rcases hx with rfl | rfl | rfl
            · exact hwin_rel.2.2.2.1.symm
            · exact hwin_rel.2.2.2.2.1.symm
            · exact hwin_rel.2.2.2.2.2.1.symm
          have hdb_w : m_w.blocks db = m1.blocks db := hoth_w_m1 db hc_ne_db.symm (hnot_in_cWin db (Or.inl rfl))
          have hsb_w : m_w.blocks sb = m1.blocks sb := hoth_w_m1 sb hc_ne_sb.symm (hnot_in_cWin sb (Or.inr (Or.inl rfl)))
          have hst_w : m_w.blocks iw.stBid = m1.blocks iw.stBid := hoth_w_m1 iw.stBid hc_ne_st.symm (hnot_in_cWin iw.stBid (Or.inr (Or.inr rfl)))
          -- Build `LocalEffect m m_w` (`alloced = (· ∈ iw_c.ownedList)`)
          have hall_fresh : ∀ b ∈ iw_c.ownedList, (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
              b ≠ os0.errnoBlk ∧ b ≠ db ∧ m.nextBlock ≤ b := by
            intro b hb; simp only [iw_c, InflateWitness.ownedList, List.mem_cons] at hb
            rcases hb with rfl | hwm
            · exact ⟨by simp [hc_none_m], hc_none_m0_b, hc_ne_err, hc_ne_db, Nat.le_trans hmu1.1 hc_ge1⟩
            · cases hw1 : cWin? with
              | none => simp [hw1] at hwm
              | some wb1 =>
                rw [hw1] at hwm; simp at hwm; subst hwm
                cases hw0 : iw.win? <;> simp only [hw0, hw1] at hwin_rel
                exact ⟨hwin_rel.2.2.2.2.2.2.2.1, hwin_rel.2.2.2.2.2.2.2.2.1, hwin_rel.2.2.2.2.2.2.2.2.2.1,
                  hwin_rel.2.2.2.1, hwin_rel.2.1⟩
          have heff_m_w : LocalEffect m m_w os os [] (fun _ => False) (fun b => b ∈ iw_c.ownedList) (fun _ => False) := by
            refine ⟨Nat.le_trans hle_m_ms hnext_w, rfl, ?_,
              fun _ _ _ htm _ => by rcases htm with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h,
              fun _ h => False.elim h, ?_⟩
            · intro b hsm _ _ _
              have hnot_own : b ∉ iw_c.ownedList := fun hm => by
                have := (hall_fresh b hm).1; rw [Option.isNone_iff_eq_none] at this; simp [this] at hsm
              exact (hoth_w_m1 b (fun heq => hnot_own (heq ▸ by simp [iw_c, InflateWitness.ownedList]))
                (fun wb1 hw1 heq => hnot_own (heq ▸ by simp [iw_c, InflateWitness.ownedList, hw1]))).trans (hmu1.2 b)
            · intro b blk hn hs
              by_cases hown : b ∈ iw_c.ownedList
              · refine ⟨(hall_fresh b hown).2.2.2.2, m_w.lt_nextBlock_of_some hs, Or.inr ⟨hown, ?_⟩⟩
                simp only [iw_c, InflateWitness.ownedList, List.mem_cons] at hown
                rcases hown with rfl | hwm
                · rw [hc_w] at hs; cases hs
                  exact ⟨hwa_ms.meta.2.2.2.1.trans hc_k, hwa_ms.meta.2.2.1.trans hc_p⟩
                · cases hw0 : iw.win? <;> cases hw1 : cWin? <;>
                    simp only [hw0, hw1, Option.toList, List.not_mem_nil, List.mem_cons, or_false] at hwin_rel hwm
                  subst hwm
                  obtain ⟨wblk1, hwb1_s, hwb1_k, hwb1_p, _⟩ := hwin_rel.2.2.2.2.2.2.2.2.2.2
                  rw [hwb1_s] at hs; cases hs; exact ⟨hwb1_k, hwb1_p⟩
              · exfalso
                rw [hoth_w_m1 b (fun heq => hown (heq ▸ by simp [iw_c, InflateWitness.ownedList]))
                  (fun wb1 hw1 heq => hown (heq ▸ by simp [iw_c, InflateWitness.ownedList, hw1])), hmu1.2 b, hn] at hs
                cases hs
          -- 7. `zmemcpy(dest, source, sizeof(z_stream));`
          (try rw [vcStmtListGen_cons_mk]); (try rw [vcStmtGen_expr_mk]); (try rw [vcExprDiscard_call_mk]); (try rw [vcExprR_call_mk])
          first
          | refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memcpy ?_
          | (rw [h.base.gEnv_lookup_none "memcpy" (by decide),
               (show Sem.enumConst? prog.tags "memcpy" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
               h.prog_fnProtos_memcpy]; dsimp only)
          try dsimp only [CTy.unqual]
          try change match (inflateCopySpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
          rw [hctr_mc]; dsimp only [CallSpec.toCallContract]
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          (try vc_steps); rw [hsz_zs]
          have hco_mc1 : Sem.coerceCallArgs m_w fmc.paramTys fmc.variadic
              [(.ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
               (.ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
               (.int .u64 112, .int .u64)] = some [.ptr db doff, .ptr sb soff, .int .u64 112] := by
            have hp : fmc.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
            have hv : fmc.variadic = false := rfl
            rw [hp, hv]; simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]; try decide
          erw [hco_mc1]; dsimp only
          rcases htc_d1 with ⟨_, _, dblk0, hp_d, hdb1, hdp0, hdin0, hdal0⟩; cases hp_d
          rcases htc_s1 with ⟨_, _, sblk0, hp_s, hsb1, hsp0, hsin0, hsal0⟩; cases hp_s
          have hsin112 : Mem.inBounds sblk0 soff 112 = true := by simpa [hsz_zs_raw] using hsin0
          have hdin112 : Mem.inBounds dblk0 doff 112 = true := by simpa [hsz_zs_raw] using hdin0
          have hrb_s : ∃ bs_s, m_w.readBytes sb soff 112 = some bs_s ∧ bs_s.length = 112 ∧
              ∀ i < 112, bs_s[i]? = some (sblk0.bytes (soff.toInt.toNat + i)) := by
            refine ⟨(List.range 112).map (fun i => sblk0.bytes (soff.toInt.toNat + i)), ?_, by simp, fun i hi => by simp [hi]⟩
            unfold Mem.readBytes; simp [hsb_w, hsb1, hsin112]
          obtain ⟨bs_s, hrd_s, hbs_s_len, hbs_s_at⟩ := hrb_s
          refine ⟨⟨db, sb, doff, soff, 112, bs_s, rfl, by
              simp only [Libc.ptrDisjointOrEq, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
              rcases hdisj_ds with h1 | h1 | h1
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h1)
              · exact Or.inr h1,
            hrd_s, validWritableRange_iff.mpr ⟨dblk0, hdb_w.trans hdb1, hdp0, hdin112⟩⟩, ?_⟩
          rintro rv_mc1 m_mc1 os_mc1 ⟨bd1, bs1, od1, os1_, n1, hargs_mc1, _, hos_mc1, hnext_mc1, hoth_mc1, hwr_mc1⟩
          subst os_mc1
          injection hargs_mc1 with ha1 ha23; injection ha1 with h1 h2; subst h1 h2
          injection ha23 with ha2 ha3; injection ha2 with h1 h2; subst h1 h2
          injection ha3 with ha3'; injection ha3' with _ hn1; subst hn1
          obtain ⟨dblk1, hdb_mc1, hwa_mc1⟩ := hwr_mc1 dblk0 bs_s (hdb_w.trans hdb1) hrd_s
          -- 8. `zmemcpy(copy, state, sizeof(struct inflate_state));`
          (try rw [vcStmtListGen_cons_mk]); (try rw [vcStmtGen_expr_mk]); (try rw [vcExprDiscard_call_mk]); (try rw [vcExprR_call_mk])
          first
          | refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memcpy ?_
          | (rw [h.base.gEnv_lookup_none "memcpy" (by decide),
               (show Sem.enumConst? prog.tags "memcpy" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
               h.prog_fnProtos_memcpy]; dsimp only)
          try dsimp only [CTy.unqual]
          try change match (inflateCopySpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
          rw [hctr_mc]; dsimp only [CallSpec.toCallContract]
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          (try vc_steps); rw [hsz_is]
          have hco_mc2 : Sem.coerceCallArgs m_mc1 fmc.paramTys fmc.variadic
              [(.ptr cBid 0, .ptr (.structTy "inflate_state")),
               (.ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
               (.int .u64 8328, .int .u64)] = some [.ptr cBid 0, .ptr iw.stBid 0, .int .u64 8328] := by
            have hp : fmc.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
            have hv : fmc.variadic = false := rfl
            rw [hp, hv]; simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]; try decide
          erw [hco_mc2]; dsimp only
          obtain ⟨stblk0, hst1, hstk0, hstp0, hstsz0, hstal0⟩ := hiw1.1
          have hst_in8328 : Mem.inBounds stblk0 0 8328 = true := by
            rw [inBounds_iff, show (0 : Int64).toInt = 0 by decide]; omega
          have hc_in8328 : Mem.inBounds cBlk1 0 8328 = true := by
            rw [inBounds_iff, hwa_ms.meta.1, show (0 : Int64).toInt = 0 by decide]; omega
          have hne_db_st : iw.stBid ≠ db := fun heq => hdb_not_own (heq ▸ by simp [InflateWitness.ownedList])
          have hst_mc1 : m_mc1.blocks iw.stBid = some stblk0 := (hoth_mc1 iw.stBid hne_db_st).trans (hst_w.trans hst1)
          have hc_mc1 : m_mc1.blocks cBid = some cBlk1 := (hoth_mc1 cBid hc_ne_db).trans hc_w
          have hrb_st : ∃ bs_st, m_mc1.readBytes iw.stBid 0 8328 = some bs_st ∧ bs_st.length = 8328 ∧
              ∀ i < 8328, bs_st[i]? = some (stblk0.bytes i) := by
            refine ⟨(List.range 8328).map (fun i => stblk0.bytes i), ?_, by simp, fun i hi => by simp [hi]⟩
            unfold Mem.readBytes; simp [hst_mc1, hst_in8328]
          obtain ⟨bs_st, hrd_st, hbs_st_len, hbs_st_at⟩ := hrb_st
          refine ⟨⟨cBid, iw.stBid, 0, 0, 8328, bs_st, rfl, by simp [Libc.ptrDisjointOrEq, hc_ne_st],
            hrd_st, validWritableRange_iff.mpr ⟨cBlk1, hc_mc1, hwa_ms.meta.2.2.1.trans hc_p, hc_in8328⟩⟩, ?_⟩
          rintro rv_mc2 m_mc2 os_mc2 ⟨bd2, bs2, od2, os2_, n2, hargs_mc2, _, hos_mc2, hnext_mc2, hoth_mc2, hwr_mc2⟩
          subst os_mc2
          injection hargs_mc2 with ha1 ha23; injection ha1 with h1 h2; subst h1 h2
          injection ha23 with ha2 ha3; injection ha2 with h1 h2; subst h1 h2
          injection ha3 with ha3'; injection ha3' with _ hn2; subst hn2
          obtain ⟨cBlk2, hc_mc2, hwa_mc2⟩ := hwr_mc2 cBlk1 bs_st hc_mc1 hrd_st
          -- `LocalEffect m_w m_mc2`
          have heff_w_mc2 : LocalEffect m_w m_mc2 os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
              (fun b => b ∈ iw_c.ownedList) (fun _ => False) (fun _ => False) := by
            have h1 : LocalEffect m_w m_mc1 os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
                (fun b => b ∈ iw_c.ownedList) (fun _ => False) (fun _ => False) :=
              ⟨hnext_mc1, rfl, fun b _ hnt _ _ => hoth_mc1 b (fun heq => hnt ⟨_, .head _, heq.symm⟩),
                fun b blk hbm _ _ => by
                  by_cases hbd : b = db
                  · subst hbd; rw [hdb_w.trans hdb1] at hbm; cases hbm
                    exact ⟨dblk1, hdb_mc1, hwa_mc1.meta, fun _ i hi => hwa_mc1.preserved i (by
                      rw [hbs_s_len]
                      rcases Nat.lt_or_ge i doff.toInt.toNat with h1 | h1
                      · exact Or.inl h1
                      · rcases Nat.lt_or_ge i (doff.toInt.toNat + 112) with h2 | h2
                        · exact False.elim (hi ⟨_, .head _, rfl, h1, h2⟩)
                        · exact Or.inr h2)⟩
                  · exact ⟨blk, (hoth_mc1 b hbd).trans hbm, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
                fun _ h => False.elim h,
                fun b blk hn hs => by
                  by_cases hbd : b = db
                  · subst hbd; rw [hdb_w.trans hdb1] at hn; cases hn
                  · rw [hoth_mc1 b hbd, hn] at hs; cases hs⟩
            have h2 : LocalEffect m_mc1 m_mc2 os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
                (fun b => b ∈ iw_c.ownedList) (fun _ => False) (fun _ => False) :=
              ⟨hnext_mc2, rfl, fun b _ _ hnm _ => hoth_mc2 b (fun heq => hnm (heq ▸ by simp [iw_c, InflateWitness.ownedList])),
                fun b blk hbm _ _ => by
                  by_cases hbc : b = cBid
                  · subst hbc; rw [hc_mc1] at hbm; cases hbm
                    exact ⟨cBlk2, hc_mc2, hwa_mc2.meta, fun hnm _ _ => False.elim (hnm (by simp [iw_c, InflateWitness.ownedList]))⟩
                  · exact ⟨blk, (hoth_mc2 b hbc).trans hbm, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
                fun _ h => False.elim h,
                fun b blk hn hs => by
                  by_cases hbc : b = cBid
                  · subst hbc; rw [hc_mc1] at hn; cases hn
                  · rw [hoth_mc2 b hbc, hn] at hs; cases hs⟩
            exact h1.trans_same h2
          -- Build `SymHeap2` on `(db, cBid)` at `m_mc2`
          have hc_ba8 : cBlk2.baseAddr.toNat % 8 = 0 := by rw [hwa_mc2.meta.2.2.2.2, hwa_ms.meta.2.2.2.2]; omega
          have hst_hrw_mc2 : HeapRwBlock m_mc2 cBid 8328 8 :=
            ⟨cBlk2, hc_mc2, hwa_mc2.meta.2.2.2.1.trans (hwa_ms.meta.2.2.2.1.trans hc_k),
              hwa_mc2.meta.2.2.1.trans (hwa_ms.meta.2.2.1.trans hc_p),
              hwa_mc2.meta.1 ▸ hwa_ms.meta.1 ▸ hc_sz8328, hwa_mc2.meta.2.1 ▸ hwa_ms.meta.2.1 ▸ hc_al8⟩
          have hc_sa_mc2 : StructAt prog.tags m_mc2 cBid 0 inflateStateSchema true FieldVals.empty :=
            HeapRwBlock.to_structAt_of_aligned hok_i hst_hrw_mc2 (fun blk hb => by
              rw [hc_mc2] at hb; cases hb; rw [isAligned_iff, show (0 : Int64).toInt = 0 by decide]
              exact ⟨by omega, by decide, by dsimp only [inflateStateSchema]; omega⟩)
          have hdb_mc2 : m_mc2.blocks db = some dblk1 := (hoth_mc2 db hc_ne_db.symm).trans hdb_mc1
          have htc_d_mc2 : TypedCell prog.tags m_mc2 (.ptr db doff) (.structTy "z_stream_s") :=
            ⟨db, doff, dblk1, rfl, hdb_mc2, hwa_mc1.meta.2.2.1.trans hdp0,
              by simpa [Mem.inBounds, hwa_mc1.meta.1] using hdin0,
              by simpa [Mem.isAligned, hwa_mc1.meta.2.2.2.2] using hdal0⟩
          have sh_c := SymHeap2.init (os := os) hc_ne_db.symm (typedCell_to_structAt_zStream h htc_d_mc2) hc_sa_mc2
          have hbu_c : BytesOutside m_mc2 m_mc2 cBid 0 inflateStateSchema [] :=
            fun h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl
          -- 9. `copy->strm = dest;`
          (try vc_unfold_to_loop); symheap_write; vc_steps
          symheap_write_bu2v sh_c , hbu_c , "strm" ,
            ⟨"strm", 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), 8, 8⟩ , (.ptr db doff)
          -- 10. `if (state->lencode == state->codes) { ... }`
          have hst_shc : m_cur.blocks iw.stBid = some stblk0 :=
            (sh_c.eff.2.2.1 iw.stBid (by simp [(hoth_mc2 iw.stBid hc_ne_st.symm).trans hst_mc1]) (by
              rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact hne_db_st hrb.symm
              · exact hc_ne_st.symm hrb.symm) id id).trans
              ((hoth_mc2 iw.stBid hc_ne_st.symm).trans hst_mc1)
          rcases hiw1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lc0, dc0, hlc0, hdc0, hcd_disj⟩
          let P_cd : SymState → Prop := fun s' =>
            s'.stack = [] ∧ s'.os = os ∧
            s'.regs = [("window", winV, .ptr (.int .u8)),
              ("copy", .ptr cBid 0, .ptr (.structTy "inflate_state")),
              ("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
              ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
              ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] ∧
            ∃ vals2_cd,
              SymHeap2 prog.tags m_mc2 os s'.mem os db doff zStreamSchema FieldVals.empty []
                cBid 0 inflateStateSchema vals2_cd ["distcode", "lencode", "strm"] (fun _ => False) ∧
              BytesOutside m_mc2 s'.mem cBid 0 inflateStateSchema ["distcode", "lencode", "strm"] ∧
              readField? prog.tags s'.mem (.ptr cBid 0) "inflate_state" "strm" = some (.ptr db doff) ∧
              (∀ doff_d : Nat, doff_d ≤ 1732 → lc0 = .ptr iw.stBid 1384 →
                dc0 = .ptr iw.stBid (Int64.ofNat (1384 + 4 * doff_d)) →
                readField? prog.tags s'.mem (.ptr cBid 0) "inflate_state" "lencode" = some (.ptr cBid 1384) ∧
                readField? prog.tags s'.mem (.ptr cBid 0) "inflate_state" "distcode" =
                  some (.ptr cBid (Int64.ofNat (1384 + 4 * doff_d)))) ∧
              (∀ blf blklf bdf blkdf,
                m1.blocks blf = some blklf → blklf.kind = .global → blklf.perm = .ro → lc0 = .ptr blf 0 →
                m1.blocks bdf = some blkdf → blkdf.kind = .global → blkdf.perm = .ro → dc0 = .ptr bdf 0 →
                readField? prog.tags s'.mem (.ptr cBid 0) "inflate_state" "lencode" = some (.ptr blf 0) ∧
                readField? prog.tags s'.mem (.ptr cBid 0) "inflate_state" "distcode" = some (.ptr bdf 0))
          refine vcStmtListGen_if_join P_cd ?_ ?_
          · rw [vcExprR_binary_mk]
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hst_shc.trans hst1.symm)).trans hlc0) ?_
            refine vcExprR_arrow_array_schema 1384 hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) rfl (by decide) ?_
            rcases hcd_disj with ⟨rfl, doff_d, rfl, hdoff_le⟩ | ⟨blf, blklf, bdf, blkdf, _, g2, g3, g4, rfl, _, g6, g7, g8, rfl⟩
            · vc_steps
              refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
              try dsimp only [kJoinOf]
              (try vc_unfold_to_loop); symheap_write
              refine vcExprR_arrow_array_schema 1384 hok_i rfl (by decide) (by decide) rfl rfl rfl
                (by zlib_schema_field_tac) rfl (by decide) ?_
              symheap_write_bu2v sh_c , hbu_c , "lencode" , ⟨"lencode", 120, .ptr codeConstTy, 8, 8⟩ , (.ptr cBid 1384)
              (try vc_unfold_to_loop); symheap_write; rw [vcExprR_binary_mk]
              refine vcExprR_arrow_array_schema 1384 hok_i rfl (by decide) (by decide) rfl rfl rfl
                (by zlib_schema_field_tac) rfl (by decide) ?_
              have hst_shc2 : m_cur.blocks iw.stBid = some stblk0 :=
                (sh_c.eff.2.2.1 iw.stBid (by simp [(hoth_mc2 iw.stBid hc_ne_st.symm).trans hst_mc1]) (by
                  rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl
                  · exact hne_db_st hrb.symm
                  · exact hc_ne_st.symm hrb.symm) id id).trans
                  ((hoth_mc2 iw.stBid hc_ne_st.symm).trans hst_mc1)
              rw [vcExprR_paren_mk, vcExprR_binary_mk]
              refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
                (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hst_shc2.trans hst1.symm)).trans hdc0) ?_
              refine vcExprR_arrow_array_schema 1384 hok_i rfl (by decide) (by decide) rfl rfl rfl
                (by zlib_schema_field_tac) rfl (by decide) ?_
              obtain ⟨c_cur, hc_cur, hmeta_c, _⟩ := sh_c.eff.2.2.2.1 cBid cBlk2 hc_mc2 (Or.inl ⟨_, .tail _ (.head _), rfl⟩) id
              have hc_sz_cur : 8328 ≤ c_cur.size := by rw [hmeta_c.1, hwa_mc2.meta.1, hwa_ms.meta.1]; exact hc_sz8328
              vc_steps
              refine vcBinary_codes_reloc hdoff_le hst_shc2 hstsz0 hc_cur hc_sz_cur hsz_ccode hsz_code ?_
              symheap_write_bu2v sh_c , hbu_c , "distcode" , ⟨"distcode", 128, .ptr codeConstTy, 8, 8⟩ ,
                (.ptr cBid (Int64.ofNat (1384 + 4 * doff_d)))
              try dsimp only [SymState.exitBlock]
              refine ⟨rfl, rfl, rfl, _, sh_c, hbu_c, sh_c.s2.readField?_eq (fld := "strm") (v := .ptr db doff),
                fun doff' _ _ hdc_eq => by
                  injection hdc_eq with _ h2
                  have hlim_c := cBlk2.sizeLt; rw [ptrDiffLimit_val] at hlim_c
                  have heq_d : doff' = doff_d := by
                    have h1' : (Int64.ofNat (1384 + 4 * doff_d)).toInt = ((1384 + 4 * doff_d : Nat) : Int) := by
                      change (Int64.ofInt ((1384 + 4 * doff_d : Nat) : Int)).toInt = _
                      exact int64_ofInt_toInt (by omega) (by omega)
                    have h2' : (Int64.ofNat (1384 + 4 * doff')).toInt = ((1384 + 4 * doff' : Nat) : Int) := by
                      change (Int64.ofInt ((1384 + 4 * doff' : Nat) : Int)).toInt = _
                      exact int64_ofInt_toInt (by omega) (by omega)
                    rw [h2] at h1'; omega
                  rw [heq_d]
                  exact ⟨sh_c.s2.readField?_eq (fld := "lencode") (v := .ptr cBid 1384),
                    sh_c.s2.readField?_eq (fld := "distcode") (v := .ptr cBid (Int64.ofNat (1384 + 4 * doff_d)))⟩,
                fun blf blklf _ _ hblf hgk _ hbad => by
                  exfalso; injection hbad with h1; subst h1; rw [hst1] at hblf; cases hblf; rw [hgk] at hstk0; cases hstk0⟩
            · have hne_blf : blf ≠ iw.stBid := fun heq => by subst heq; rw [hst1] at g2; cases g2; rw [g3] at hstk0; cases hstk0
              vc_steps
              refine ⟨fun hc => False.elim (by
                  have h0_ne : ((0 : Int64) == 1384) = false := by decide
                  simp [h0_ne] at hc),
                fun _ => ?_⟩
              have hcopy_ptr_at : ∀ (offN : Nat) (v : Val), offN = 120 ∨ offN = 128 →
                  Sem.readVal prog.tags m1 iw.stBid (Int64.ofInt ((0 : Int64).toInt + (offN : Int))) (.ptr codeConstTy) = some v →
                  Sem.readVal prog.tags m_mc2 cBid (Int64.ofInt ((0 : Int64).toInt + (offN : Int))) (.ptr codeConstTy) = some v := by
                intro offN v hoff hrd
                have ho_i : (Int64.ofInt ((0 : Int64).toInt + (offN : Int))).toInt = (offN : Int) := by
                  rcases hoff with rfl | rfl <;> decide
                have ho_n : (Int64.ofInt ((0 : Int64).toInt + (offN : Int))).toInt.toNat = offN := by
                  rcases hoff with rfl | rfl <;> decide
                refine readVal_congr_bytes_copy hst1 hc_mc2 (fun _ _ h => by cases h)
                  (inBounds_iff.mpr ⟨by omega, by rw [sizeofTy_ptr, ho_i, hwa_mc2.meta.1, hwa_ms.meta.1]; omega⟩)
                  (fun al hdiv8 ha1 => by
                    have hpos := (isAligned_iff.mp ha1).2.1
                    rw [isAligned_iff, ho_i]
                    have hba_c : cBlk2.baseAddr.toNat % al = 0 := by
                      rw [← Nat.mod_mod_of_dvd _ hdiv8, hc_ba8]; exact Nat.zero_mod _
                    have hoff_al : (offN : Int).toNat % al = 0 := by
                      have h8 : (offN : Int).toNat % 8 = 0 := by rcases hoff with rfl | rfl <;> decide
                      rw [← Nat.mod_mod_of_dvd _ hdiv8, h8]; exact Nat.zero_mod _
                    refine ⟨by omega, hpos, ?_⟩
                    rw [Nat.add_mod, hba_c, hoff_al]; exact Nat.zero_mod _)
                  (fun i hi => by
                    rw [sizeofTy_ptr] at hi; rw [ho_n]
                    have hw := hwa_mc2.written (offN + i) (by rw [hbs_st_len]; omega)
                    have h0n : (0 : Int64).toInt.toNat = 0 := by decide
                    rw [h0n, Nat.zero_add] at hw
                    have := hbs_st_at (offN + i) (by omega)
                    rw [List.getElem?_eq_getElem (by omega)] at this; injection this with h; rw [← h]; exact hw) hrd
              refine ⟨rfl, rfl, rfl, _, sh_c.widen_written (w1' := []) (w2' := ["distcode", "lencode", "strm"])
                (fun _ hk => hk) (fun _ hk => by simp at hk ⊢; exact Or.inr (Or.inr hk)),
                hbu_c.widen_written (fun _ hk => by simp at hk ⊢; exact Or.inr (Or.inr hk)),
                sh_c.s2.readField?_eq (fld := "strm") (v := .ptr db doff),
                fun _ _ hbad _ => by exfalso; injection hbad with h _; exact hne_blf h,
                fun blf' _ bdf' _ _ _ _ h1 _ _ _ h2 => by
                  injection h1 with hblf _; subst hblf; injection h2 with hbdf _; subst hbdf
                  refine ⟨(sh_c.readField?_unchanged2 hcomp_i rfl (by decide)).trans ?_,
                    (sh_c.readField?_unchanged2 hcomp_i rfl (by decide)).trans ?_⟩
                  · have hfl_lc : fieldLayout? prog.tags (.structTy "inflate_state") "lencode" = some (120, .ptr codeConstTy) :=
                      hok_i.fieldLayoutSome ⟨"lencode", 120, .ptr codeConstTy, 8, 8⟩
                        (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "lencode" = some _)).1
                    unfold readField? at hlc0 ⊢
                    rw [hfl_lc] at hlc0 ⊢; dsimp only [bind, Option.bind] at hlc0 ⊢
                    exact hcopy_ptr_at 120 (.ptr blf 0) (Or.inl rfl) hlc0
                  · have hfl_dc : fieldLayout? prog.tags (.structTy "inflate_state") "distcode" = some (128, .ptr codeConstTy) :=
                      hok_i.fieldLayoutSome ⟨"distcode", 128, .ptr codeConstTy, 8, 8⟩
                        (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "distcode" = some _)).1
                    unfold readField? at hdc0 ⊢
                    rw [hfl_dc] at hdc0 ⊢; dsimp only [bind, Option.bind] at hdc0 ⊢
                    exact hcopy_ptr_at 128 (.ptr bdf 0) (Or.inr rfl) hdc0⟩
          · -- 11. `copy->next = copy->codes + (state->next - state->codes);`
            rintro ⟨regs_cd, stk_cd, m_cd, os_cd⟩ ⟨hstk_cd, hos_cd, hregs_cd, vals2_cd, sh_cd, hbu_cd, hstrm_cd, hcd_int_cd, hcd_fix_cd⟩
            dsimp only at hstk_cd hos_cd hregs_cd sh_cd hbu_cd hstrm_cd hcd_int_cd hcd_fix_cd
            subst regs_cd stk_cd os_cd
            rcases hiw1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨nidx, hnidx_le, hnext0⟩
            have hst_cd : m_cd.blocks iw.stBid = some stblk0 :=
              (sh_cd.eff.2.2.1 iw.stBid (by simp [(hoth_mc2 iw.stBid hc_ne_st.symm).trans hst_mc1]) (by
                rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact hne_db_st hrb.symm
                · exact hc_ne_st.symm hrb.symm) id id).trans
                ((hoth_mc2 iw.stBid hc_ne_st.symm).trans hst_mc1)
            (try vc_unfold_to_loop); symheap_write; rw [vcExprR_binary_mk]
            refine vcExprR_arrow_array_schema 1384 hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) rfl (by decide) ?_
            rw [vcExprR_paren_mk, vcExprR_binary_mk]
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hst_cd.trans hst1.symm)).trans hnext0) ?_
            refine vcExprR_arrow_array_schema 1384 hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) rfl (by decide) ?_
            obtain ⟨c_cur, hc_cur, hmeta_c, _⟩ := sh_cd.eff.2.2.2.1 cBid cBlk2 hc_mc2 (Or.inl ⟨_, .tail _ (.head _), rfl⟩) id
            have hc_sz_cur : 8328 ≤ c_cur.size := by rw [hmeta_c.1, hwa_mc2.meta.1, hwa_ms.meta.1]; exact hc_sz8328
            have sh_nx := SymHeap2.init (os := os) hc_ne_db.symm sh_cd.s1 sh_cd.s2
            have hbu_nx : BytesOutside m_cd m_cd cBid 0 inflateStateSchema [] :=
              fun h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl
            vc_steps
            refine vcBinary_codes_reloc hnidx_le hst_cd hstsz0 hc_cur hc_sz_cur hsz_code hsz_code ?_
            symheap_write_bu2v sh_nx , hbu_nx , "next" , ⟨"next", 160, .ptr codeCTy, 8, 8⟩ ,
              (.ptr cBid (Int64.ofNat (1384 + 4 * nidx)))
            let m_cd' := m_cur
            -- 12. `if (window != Z_NULL) zmemcpy(window, state->window, state->whave);`
            let P_wcp : SymState → Prop := fun s' =>
              s'.stack = [] ∧ s'.os = os ∧
              s'.regs = [("window", winV, .ptr (.int .u8)),
                ("copy", .ptr cBid 0, .ptr (.structTy "inflate_state")),
                ("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
                ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
                ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] ∧
              LocalEffect m_cd' s'.mem os os [] (fun b => b ∈ iw_c.ownedList) (fun _ => False) (fun _ => False) ∧
              (∀ x, (∀ wb1, cWin? = some wb1 → x ≠ wb1) → s'.mem.blocks x = m_cd'.blocks x) ∧
              (∀ wb0 wb1 wblk0, iw.win? = some wb0 → cWin? = some wb1 → m1.blocks wb0 = some wblk0 →
                ∃ wblk1', s'.mem.blocks wb1 = some wblk1' ∧ wblk1'.kind = .heap ∧ wblk1'.perm = .rw ∧
                  2 ^ wbits0 ≤ wblk1'.size ∧ 1 ≤ wblk1'.align ∧
                  (∀ j < whave0, wblk1'.bytes j = wblk0.bytes j))
            refine vcStmtListGen_if_join P_wcp ?_ ?_
            · rw [vcExprR_binary_mk]; vc_steps
              rcases option_eq_none_or_some iw.win? with hw0 | ⟨wb0, hw0⟩ <;>
                rcases option_eq_none_or_some cWin? with hw1 | ⟨wb1, hw1⟩ <;>
                simp only [hw0, hw1] at hwin_rel
              · subst hwin_rel; vc_steps
                refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
                exact ⟨rfl, rfl, rfl,
                  le_widen (LocalEffect.refl _ _) (fun _ h => by cases h) (fun _ h => False.elim h),
                  fun _ _ => rfl, fun _ _ _ h _ _ => by rw [hw0] at h; cases h⟩
              · rcases hwin_rel with ⟨rfl, _, hne1, hne2, hne3, hne4, hne5, _, _, _, wblk1, hwb1_w, hwb1_k, hwb1_p, hwb1_sz, hwb1_al⟩
                vc_steps
                refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
                try dsimp only [kJoinOf]
                rw [hw0] at hwin_m0
                rcases hwin_m0 with ⟨hwbits_lo, hwbits_hi, hwf0, wblk0, hmwb0, _, _, hwsz0_le, _, hrest_w0⟩
                have hwh_le_pow : whave0 ≤ 2 ^ wbits0 := by
                  rcases hrest_w0 with ⟨_, h0, _⟩ | ⟨hws, hwh, _⟩
                  · rw [h0]; exact Nat.zero_le _
                  · rw [← hws]; exact hwh
                have hst_cur : m_cd'.blocks iw.stBid = some stblk0 :=
                  (sh_nx.eff.2.2.1 iw.stBid (by simp [hst_cd]) (by
                    rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl
                    · exact hne_db_st hrb.symm
                    · exact hc_ne_st.symm hrb.symm) id id).trans hst_cd
                have hwb0_cur : m_cd'.blocks wb0 = some wblk0 := by
                  have hne_wb0_c : wb0 ≠ cBid := fun heq => by rw [← heq, ← hmu1.2 wb0, hmwb0] at hc_none_m; cases hc_none_m
                  have hne_wb0_db : wb0 ≠ db := fun heq => hdb_not_own (heq ▸ by simp [InflateWitness.ownedList, hw0])
                  have h1 : m_w.blocks wb0 = some wblk0 := (hoth_w_m1 wb0 hne_wb0_c (fun _ h => by rw [hw1] at h; injection h with h; subst h; exact hne5.symm)).trans hmwb0
                  have h2 : m_mc2.blocks wb0 = some wblk0 := (hoth_mc2 wb0 hne_wb0_c).trans ((hoth_mc1 wb0 hne_wb0_db).trans h1)
                  have h3 : m_cd.blocks wb0 = some wblk0 := (sh_cd.eff.2.2.1 wb0 (by simp [h2]) (by
                    rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl
                    · exact hne_wb0_db hrb.symm
                    · exact hne_wb0_c hrb.symm) id id).trans h2
                  exact (sh_nx.eff.2.2.1 wb0 (by simp [h3]) (by
                    rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl
                    · exact hne_wb0_db hrb.symm
                    · exact hne_wb0_c hrb.symm) id id).trans h3
                have hwb1_cur : m_cd'.blocks wb1 = some wblk1 := by
                  have h2 : m_mc2.blocks wb1 = some wblk1 := (hoth_mc2 wb1 hne1).trans ((hoth_mc1 wb1 hne2).trans hwb1_w)
                  have h3 : m_cd.blocks wb1 = some wblk1 := (sh_cd.eff.2.2.1 wb1 (by simp [h2]) (by
                    rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl
                    · exact hne2 hrb.symm
                    · exact hne1 hrb.symm) id id).trans h2
                  exact (sh_nx.eff.2.2.1 wb1 (by simp [h3]) (by
                    rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl
                    · exact hne2 hrb.symm
                    · exact hne1 hrb.symm) id id).trans h3
                (try rw [vcStmtGen_expr_mk]); (try rw [vcExprDiscard_call_mk]); (try rw [vcExprR_call_mk])
                first
                | refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memcpy ?_
                | (rw [h.base.gEnv_lookup_none "memcpy" (by decide),
                     (show Sem.enumConst? prog.tags "memcpy" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
                     h.prog_fnProtos_memcpy]; dsimp only)
                try dsimp only [CTy.unqual]
                try change match (inflateCopySpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
                rw [hctr_mc]; dsimp only [CallSpec.toCallContract]
                refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                (try unfold vcCallArgs); (try vc_step)
                (try unfold vcCallArgs)
                refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
                  (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hst_cur.trans hst1.symm)).trans hwf0) ?_
                (try unfold vcCallArgs)
                obtain ⟨hwh_lt, hwh_rf⟩ := readField?_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl
                  ((readNatField?_congr_block prog.tags (hst_cur.trans hst1.symm)).trans hwhave0_f)
                refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
                  (by zlib_schema_field_tac) (by decide) hwh_rf ?_
                (try unfold vcCallArgs); vc_steps
                have hco_mc3 : Sem.coerceCallArgs m_cd' fmc.paramTys fmc.variadic
                    [(.ptr wb1 0, .ptr (.int .u8)), (.ptr wb0 0, .ptr (.int .u8)),
                     (.int .u32 (BitVec.ofNat IntKind.u32.bits whave0), .int .u32)] =
                    some [.ptr wb1 0, .ptr wb0 0, .int .u64 (BitVec.ofNat 64 whave0)] := by
                  have hp : fmc.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
                  have hv : fmc.variadic = false := rfl
                  have hwh_lt32 : whave0 < 4294967296 := by simpa [IntKind.bits] using hwh_lt
                  rw [hp, hv]
                  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
                    Sem.ofIntCast, IntKind.signed, IntKind.bits]
                  have hmod : (whave0 : Int) % 4294967296 = (whave0 : Int) := by omega
                  rw [hmod, BitVec.ofInt_natCast]
                erw [hco_mc3]; dsimp only
                have hwh64 : (BitVec.ofNat 64 whave0).toNat = whave0 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hin_wb0 : Mem.inBounds wblk0 0 whave0 = true := by
                  rw [inBounds_iff, show (0 : Int64).toInt = 0 by decide]; omega
                have hin_wb1 : Mem.inBounds wblk1 0 whave0 = true := by
                  rw [inBounds_iff, show (0 : Int64).toInt = 0 by decide]; omega
                have hrb_w0 : ∃ bs_w, m_cd'.readBytes wb0 0 whave0 = some bs_w ∧ bs_w.length = whave0 ∧
                    ∀ j < whave0, bs_w[j]? = some (wblk0.bytes j) := by
                  refine ⟨(List.range whave0).map (fun i => wblk0.bytes i), ?_, by simp, fun j hj => by simp [hj]⟩
                  unfold Mem.readBytes; simp [hwb0_cur, hin_wb0]
                obtain ⟨bs_w, hrd_w0, hbs_w_len, hbs_w_at⟩ := hrb_w0
                refine ⟨⟨wb1, wb0, 0, 0, BitVec.ofNat 64 whave0, bs_w, rfl, by simp [Libc.ptrDisjointOrEq, hne5],
                  (by rw [hwh64]; exact hrd_w0), validWritableRange_iff.mpr ⟨wblk1, hwb1_cur, hwb1_p, (by rw [hwh64]; exact hin_wb1)⟩⟩, ?_⟩
                rintro rv_mc3 m_mc3 os_mc3 ⟨bd3, bs3, od3, os3_, n3, hargs_mc3, _, hos_mc3, hnext_mc3, hoth_mc3, hwr_mc3⟩
                subst os_mc3
                injection hargs_mc3 with ha1 ha23; injection ha1 with h1 h2; subst h1 h2
                injection ha23 with ha2 ha3; injection ha2 with h1 h2; subst h1 h2
                injection ha3 with ha3'; injection ha3' with _ hn3; subst hn3
                obtain ⟨wblk1', hwb1_mc3, hwa_mc3⟩ := hwr_mc3 wblk1 bs_w hwb1_cur (by rw [hwh64]; exact hrd_w0)
                have heff_wcp : LocalEffect m_cd' m_mc3 os os [] (fun b => b ∈ iw_c.ownedList) (fun _ => False) (fun _ => False) :=
                  ⟨hnext_mc3, rfl,
                    fun b _ _ hnm _ => hoth_mc3 b (fun heq => hnm (heq ▸ by simp [iw_c, InflateWitness.ownedList, hw1])),
                    fun b blk hbm _ _ => by
                      by_cases hbw : b = wb1
                      · subst hbw; rw [hwb1_cur] at hbm; cases hbm
                        exact ⟨wblk1', hwb1_mc3, hwa_mc3.meta, fun hnm _ _ => False.elim (hnm (by simp [iw_c, InflateWitness.ownedList, hw1]))⟩
                      · exact ⟨blk, (hoth_mc3 b hbw).trans hbm, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
                    fun _ h => False.elim h,
                    fun b blk hn hs => by
                      by_cases hbw : b = wb1
                      · subst hbw; rw [hwb1_cur] at hn; cases hn
                      · rw [hoth_mc3 b hbw, hn] at hs; cases hs⟩
                refine ⟨rfl, rfl, rfl, heff_wcp, fun x hx => hoth_mc3 x (hx wb1 hw1),
                  fun wb0' wb1' wblk0' h1 h2 h3 => by
                    rw [hw0] at h1; injection h1 with h1; subst h1
                    rw [hw1] at h2; injection h2 with h2; subst h2
                    rw [hmwb0] at h3; cases h3
                    refine ⟨wblk1', hwb1_mc3, hwa_mc3.meta.2.2.2.1.trans hwb1_k, hwa_mc3.meta.2.2.1.trans hwb1_p,
                      hwa_mc3.meta.1 ▸ hwb1_sz, hwa_mc3.meta.2.1 ▸ hwb1_al, fun j hj => ?_⟩
                    have hw := hwa_mc3.written j (by omega)
                    have h0n : (0 : Int64).toInt.toNat = 0 := by decide
                    rw [h0n, Nat.zero_add] at hw
                    have := hbs_w_at j hj; rw [List.getElem?_eq_getElem (by omega)] at this
                    injection this with h; rw [← h]; exact hw⟩
            · -- 13. `copy->window = window; dest->state = (struct internal_state FAR *)copy; return Z_OK;`
              rintro ⟨regs_wcp, stk_wcp, m_wcp, os_wcp⟩ ⟨hstk_wcp, hos_wcp, hregs_wcp, heff_wcp, hoth_wcp, hwin_copied⟩
              dsimp only at hstk_wcp hos_wcp hregs_wcp heff_wcp hoth_wcp hwin_copied
              subst regs_wcp stk_wcp os_wcp
              have hdb_wcp : m_wcp.blocks db = m_cd'.blocks db := hoth_wcp db (hnot_in_cWin db (Or.inl rfl))
              have hc_wcp : m_wcp.blocks cBid = m_cd'.blocks cBid := hoth_wcp cBid (fun wb1 h => (hdisj_c wb1 h).symm)
              have hwinV_ty : ValScalarTyped (.ptr (.int .u8)) winV := by
                rcases option_eq_none_or_some iw.win? with hw0 | ⟨wb0, hw0⟩ <;>
                  rcases option_eq_none_or_some cWin? with hw1 | ⟨wb1, hw1⟩ <;>
                  simp only [hw0, hw1] at hwin_rel
                · subst hwin_rel; exact Or.inl rfl
                · rw [hwin_rel.1]; exact Or.inr ⟨_, _, rfl⟩
              have sh_fin := SymHeap2.init (os := os) hc_ne_db.symm
                (sh_nx.s1.congr_blocks hdb_wcp) (sh_nx.s2.congr_blocks hc_wcp)
              have hbu_fin : BytesOutside m_wcp m_wcp cBid 0 inflateStateSchema [] :=
                fun h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl
              have hwinV_nu : winV ≠ .undef := by
                rcases hwinV_ty with rfl | ⟨_, _, rfl⟩ <;> nofun
              (try vc_unfold_to_loop); symheap_write; vc_steps
              try simp only [hwinV_nu, ne_eq, not_false_eq_true, true_and]
              refine SymHeap2.vc_assign_eq2_by_mem_bu2 sh_fin hbu_fin (cv := winV)
                (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? "window" = some ⟨"window", 88, .ptr (.int .u8), 8, 8⟩)).1
                rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide) (fun _ hp => by cases hp)
                (by rcases option_eq_none_or_some iw.win? with hw0 | ⟨wb0, hw0⟩ <;>
                      rcases option_eq_none_or_some cWin? with hw1 | ⟨wb1, hw1⟩ <;>
                      simp only [hw0, hw1] at hwin_rel
                    · subst hwin_rel; rfl
                    · rw [hwin_rel.1]; rfl)
                hwinV_ty ?_
              try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
              intro m_win_s sh_fin hbu_fin
              (try vc_unfold_to_loop); symheap_write; vc_steps
              refine SymHeap2.vc_assign_eq1_by_mem_bu2 sh_fin hbu_fin (cv := .ptr cBid 0)
                (StructSchema.field?_mem (by zlib_schema_field_tac : zStreamSchema.field? "state" = some ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)).1
                rfl rfl (by decide) (fun _ hp => by cases hp)
                (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?])
                (Or.inr ⟨cBid, 0, rfl⟩) ?_
              try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
              intro m_fin sh_fin hbu_fin
              vc_steps
              -- Compose `LocalEffect m m_fin` (`mr = [(db, doff..doff+112)], mb = False, alloced = (· ∈ iw_c.ownedList)`)!
              have heff_sh_cd_w : LocalEffect m_mc2 m_cd' os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
                  (fun b => b ∈ iw_c.ownedList) (fun _ => False) (fun _ => False) :=
                (le_widen sh_cd.eff (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl
                  · exact Or.inl (.head _)
                  · exact Or.inr (by simp [iw_c, InflateWitness.ownedList])) (fun _ h => False.elim h)).trans_same
                (le_widen sh_nx.eff (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl
                  · exact Or.inl (.head _)
                  · exact Or.inr (by simp [iw_c, InflateWitness.ownedList])) (fun _ h => False.elim h))
              have heff_sh_fin_w : LocalEffect m_wcp m_fin os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
                  (fun b => b ∈ iw_c.ownedList) (fun _ => False) (fun _ => False) :=
                le_widen sh_fin.eff (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl
                  · exact Or.inl (.head _)
                  · exact Or.inr (by simp [iw_c, InflateWitness.ownedList])) (fun _ h => False.elim h)
              have heff_w_fin : LocalEffect m_w m_fin os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
                  (fun b => b ∈ iw_c.ownedList) (fun _ => False) (fun _ => False) :=
                heff_w_mc2.trans_same (heff_sh_cd_w.trans_same
                  ((le_widen heff_wcp (fun _ h => by cases h)).trans_same heff_sh_fin_w))
              have heff_all : LocalEffect m m_fin os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
                  (fun _ => False) (fun b => b ∈ iw_c.ownedList) (fun _ => False) := by
                have htr := heff_m_w.trans heff_w_fin
                refine ⟨htr.1, rfl, ?_, ?_, fun _ h => False.elim h, ?_⟩
                · intro b hsm hnt _ _
                  have hnot_own : b ∉ iw_c.ownedList := fun hm => by
                    have := (hall_fresh b hm).1; rw [Option.isNone_iff_eq_none] at this; simp [this] at hsm
                  exact htr.2.2.1 b hsm (by simpa using hnt) (by simp [hnot_own]) (by simp)
                · intro b blk hbm htm _
                  have hnot_own : b ∉ iw_c.ownedList := fun hm => by
                    have := (hall_fresh b hm).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hbm; cases hbm
                  obtain ⟨blk', hbm', hmeta, hbytes⟩ := htr.2.2.2.1 b blk hbm
                    (Or.inl (htm.elim (fun ht => by simpa using ht) False.elim)) (by simp)
                  exact ⟨blk', hbm', hmeta, fun _ i hi => hbytes (by simp [hnot_own]) i (by simpa using hi)⟩
                · intro b blk hn hs
                  obtain ⟨hge, hlt, hor⟩ := htr.2.2.2.2.2 b blk hn hs
                  exact ⟨hge, hlt, hor.imp id (fun ⟨ha, hk, hp⟩ => ⟨by simpa using ha, hk, hp⟩)⟩
              have hlib_fin : LibGlobalsOk prog gEnv m0 os0 m_fin os :=
                LocalEffect.to_libGlobalsOk hlib heff_all (fun b hm0b _ =>
                  ⟨(by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; rw [← hrb] at hm0b
                       rw [Option.isNone_iff_eq_none.mp hm0_db] at hm0b; cases hm0b), id, id⟩)
              -- Establish `InflateStateInv.of_copy` at `m_fin`!
              obtain ⟨cBlk_cd, hc_cd, hmeta_nx, _⟩ := sh_nx.eff.2.2.2.1 cBid c_cur hc_cur (Or.inl ⟨_, .tail _ (.head _), rfl⟩) id
              obtain ⟨cBlk_f, hc_f, hmeta_f, _⟩ := sh_fin.eff.2.2.2.1 cBid cBlk_cd (hc_wcp.trans hc_cd) (Or.inl ⟨_, .tail _ (.head _), rfl⟩) id
              have hst_hrw_f : HeapRwBlock m_fin cBid 8328 8 :=
                ⟨cBlk_f, hc_f,
                  hmeta_f.2.2.2.1.trans (hmeta_nx.2.2.2.1.trans (hmeta_c.2.2.2.1.trans (hwa_mc2.meta.2.2.2.1.trans (hwa_ms.meta.2.2.2.1.trans hc_k)))),
                  hmeta_f.2.2.1.trans (hmeta_nx.2.2.1.trans (hmeta_c.2.2.1.trans (hwa_mc2.meta.2.2.1.trans (hwa_ms.meta.2.2.1.trans hc_p)))),
                  hmeta_f.1 ▸ hmeta_nx.1 ▸ hmeta_c.1 ▸ hwa_mc2.meta.1 ▸ hwa_ms.meta.1 ▸ hc_sz8328,
                  hmeta_f.2.1 ▸ hmeta_nx.2.1 ▸ hmeta_c.2.1 ▸ hwa_mc2.meta.2.1 ▸ hwa_ms.meta.2.1 ▸ hc_al8⟩
              have hbu_cd_nx : BytesOutside m_mc2 m_cd' cBid 0 inflateStateSchema ["next", "distcode", "lencode", "strm"] :=
                fun hm1 hm2 i hni =>
                  (hbu_nx hc_cur hm2 i (fun ⟨f, h1, h2, h3, h4⟩ => hni ⟨f, by simp at h1; simp [h1], h2, h3, h4⟩)).trans
                    (hbu_cd hm1 hc_cur i (fun ⟨f, h1, h2, h3, h4⟩ => hni ⟨f, .tail _ h1, h2, h3, h4⟩))
              have hcopy_bytes := inflateCopy_state_bytes_eq hok_i hc_mc2 hc_cd (hc_wcp.trans hc_cd) hc_f
                hbu_cd_nx hbu_fin hwa_mc2 hbs_st_len hbs_st_at
              have hdest_3 : ∀ fld ∈ (["zalloc", "zfree", "opaque"] : List String),
                  readField? prog.tags m_fin (.ptr db doff) "z_stream_s" fld =
                    readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := by
                intro fld hfm
                rw [sh_fin.readField?_unchanged1 hcomp_s rfl (by intro h; simp at h; subst h; simp at hfm),
                    readField?_congr_block prog.tags hdb_wcp,
                    sh_nx.readField?_unchanged1 hcomp_s rfl (by simp),
                    sh_cd.readField?_unchanged1 hcomp_s rfl (by simp)]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hfm
                rcases hfm with rfl | rfl | rfl
                · rw [hs_za1]
                  exact inflateCopy_dest_field_eq
                    (fd := ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
                      [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false), 8, 8⟩)
                    hok_s hsb1 hdb_mc2 hdin112 hsin112 hdal0 hwa_mc1 hbs_s_len hbs_s_at
                    (by zlib_schema_field_tac) rfl (by decide) (by decide) (fun _ _ h => by cases h) hs_za1
                · rw [hs_zf1]
                  exact inflateCopy_dest_field_eq
                    (fd := ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
                      [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
                    hok_s hsb1 hdb_mc2 hdin112 hsin112 hdal0 hwa_mc1 hbs_s_len hbs_s_at
                    (by zlib_schema_field_tac) rfl (by decide) (by decide) (fun _ _ h => by cases h) hs_zf1
                · rw [hs_op1]
                  exact inflateCopy_dest_field_eq
                    (fd := ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩)
                    hok_s hsb1 hdb_mc2 hdin112 hsin112 hdal0 hwa_mc1 hbs_s_len hbs_s_at
                    (by zlib_schema_field_tac) rfl (by decide) (by decide) (fun _ _ h => by cases h) hs_op1
              have hiw_c_inv : InflateStateInv prog.tags gEnv m_fin (.ptr db doff) iw_c :=
                InflateStateInv.of_copy hok_i hcomp_i hiw1 hst1 hst_hrw_f hc_f
                  (by rw [hmeta_f.2.2.2.2, hmeta_nx.2.2.2.2, hmeta_c.2.2.2.2]; exact hc_ba8)
                  hdisj_c (sh_fin.s1.readField?_eq (fld := "state") (v := .ptr cBid 0)) hdest_3
                  ((sh_fin.readField?_unchanged2 hcomp_i rfl (by decide)).trans
                    ((readField?_congr_block prog.tags hc_wcp).trans
                      ((sh_nx.readField?_unchanged2 hcomp_i rfl (by decide)).trans hstrm_cd)))
                  hcopy_bytes
                  (fun nidx' _ hnx' => by
                    have heq_n : nidx' = nidx := by
                      have := hnext0.symm.trans hnx'; injection this with hp; injection hp with _ ho
                      have h1' : (Int64.ofNat (1384 + 4 * nidx)).toInt = ((1384 + 4 * nidx : Nat) : Int) := by
                        change (Int64.ofInt ((1384 + 4 * nidx : Nat) : Int)).toInt = _
                        exact int64_ofInt_toInt (by omega) (by omega)
                      have h2' : (Int64.ofNat (1384 + 4 * nidx')).toInt = ((1384 + 4 * nidx' : Nat) : Int) := by
                        change (Int64.ofInt ((1384 + 4 * nidx' : Nat) : Int)).toInt = _
                        exact int64_ofInt_toInt (by omega) (by omega)
                      rw [ho] at h1'; omega
                    rw [heq_n]
                    exact (sh_fin.readField?_unchanged2 hcomp_i rfl (by decide)).trans
                      ((readField?_congr_block prog.tags hc_wcp).trans
                        (sh_nx.s2.readField?_eq (fld := "next") (v := .ptr cBid (Int64.ofNat (1384 + 4 * nidx))))))
                  (fun doff_d hle hlc' hdc' => by
                    have h1 : lc0 = .ptr iw.stBid 1384 := Option.some.inj (hlc0.symm.trans hlc')
                    have h2 : dc0 = .ptr iw.stBid (Int64.ofNat (1384 + 4 * doff_d)) := Option.some.inj (hdc0.symm.trans hdc')
                    obtain ⟨rl, rd⟩ := hcd_int_cd doff_d hle h1 h2
                    exact ⟨(sh_fin.readField?_unchanged2 hcomp_i rfl (by decide)).trans
                        ((readField?_congr_block prog.tags hc_wcp).trans
                           ((sh_nx.readField?_unchanged2 hcomp_i rfl (by decide)).trans rl)),
                      (sh_fin.readField?_unchanged2 hcomp_i rfl (by decide)).trans
                        ((readField?_congr_block prog.tags hc_wcp).trans
                          ((sh_nx.readField?_unchanged2 hcomp_i rfl (by decide)).trans rd))⟩)
                  (fun blf blklf bdf blkdf _ g2 g3 g4 hlc' _ g6 g7 g8 hdc' => by
                    have h1 : lc0 = .ptr blf 0 := Option.some.inj (hlc0.symm.trans hlc')
                    have h2 : dc0 = .ptr bdf 0 := Option.some.inj (hdc0.symm.trans hdc')
                    obtain ⟨rl, rd⟩ := hcd_fix_cd blf blklf bdf blkdf g2 g3 g4 h1 g6 g7 g8 h2
                    exact ⟨(sh_fin.readField?_unchanged2 hcomp_i rfl (by decide)).trans
                        ((readField?_congr_block prog.tags hc_wcp).trans
                          ((sh_nx.readField?_unchanged2 hcomp_i rfl (by decide)).trans rl)),
                      (sh_fin.readField?_unchanged2 hcomp_i rfl (by decide)).trans
                        ((readField?_congr_block prog.tags hc_wcp).trans
                          ((sh_nx.readField?_unchanged2 hcomp_i rfl (by decide)).trans rd))⟩)
                  (by
                    rcases option_eq_none_or_some iw.win? with hw0 | ⟨wb0, hw0⟩ <;>
                      rcases option_eq_none_or_some cWin? with hw1 | ⟨wb1, hw1⟩ <;>
                      simp only [iw_c, hw0, hw1] at hwin_rel ⊢
                    · rw [hwin_rel] at sh_fin; exact sh_fin.s2.readField?_eq (fld := "window") (v := .null)
                    · rw [hwin_rel.1] at sh_fin
                      refine ⟨sh_fin.s2.readField?_eq (fld := "window") (v := .ptr wb1 0), fun wb' wh' wblk0' hwb' hwh' hmwb0' => ?_⟩
                      have : wb' = wbits0 := Option.some.inj (hwb'.symm.trans hwbits0_f); subst this
                      have : wh' = whave0 := Option.some.inj (hwh'.symm.trans hwhave0_f); subst this
                      obtain ⟨wblk1', hwb1', hwk1', hwp1', hwsz1', hwal1', hbytes1'⟩ := hwin_copied wb0 wb1 wblk0' hw0 hw1 hmwb0'
                      have hwb1_fin : m_fin.blocks wb1 = some wblk1' :=
                        (sh_fin.eff.2.2.1 wb1 (by simp [hwb1']) (by
                          rintro ⟨r, hr, hrb⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                          rcases hr with rfl | rfl
                          · exact hwin_rel.2.2.2.1 hrb.symm
                          · exact hwin_rel.2.2.1 hrb.symm) id id).trans hwb1'
                      exact ⟨wblk1', hwb1_fin, hwk1', hwp1', hwsz1', hwal1', hbytes1'⟩)
                  (fun b blk hbm hgl hro => by
                    have hbm_m : m.blocks b = some blk := by rw [← hmu1.2 b]; exact hbm
                    have hne_db : b ≠ db := by intro heq; subst heq; rw [← hmu1.2 b, hdb1] at hbm_m; cases hbm_m; rw [hro] at hdp0; cases hdp0
                    have hnot_own : b ∉ iw_c.ownedList := fun hm => by
                      have := (hall_fresh b hm).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hbm_m; cases hbm_m
                    exact (heff_all.2.2.1 b (by simp [hbm_m])
                      (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_db hrb.symm) id id).trans (hmu1.2 b).symm)
              exact ⟨rfl, hlib_fin, .ptr db doff, .ptr sb soff, 0, rfl, rfl,
                Or.inr ⟨db, doff, rfl, Or.inl ⟨rfl, iw_c, hiw_c_inv,
                  fun b hb => let ⟨a, b', c, d, _⟩ := hall_fresh b hb; ⟨a, b', c, d⟩, heff_all⟩⟩⟩

noncomputable def inflateCopySpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateCopy
      (InflateCopyPre prog gEnv m0 os0) (InflateCopyPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateCopySpecs h userExt)
    inflateTU_fn_inflateCopy inflateCopyAnn
    (InflateCopyPre prog gEnv m0 os0) (InflateCopyPost prog gEnv m0 os0)
    h.prog_fns_inflateCopy inflateCopyAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateCopy] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, d0, s0, rfl, hd0, _⟩ ⟨hos, _, d1, s1, _, hargs1, _, hor⟩
      subst os'
      injection hargs1 with h1 h2; injection h2 with h2; subst h1 h2
      rcases hor with ⟨_, _, hmu⟩ | ⟨db, doff, rfl, hres⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hd0 with hbad | ⟨db', doff', hpt, ⟨_, _, dblk, hp2, hdb0, _⟩, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hp2
        rcases hres with ⟨_, iw_c, _, _, heff⟩ | ⟨_, heff⟩ <;>
        · refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, id⟩⟩
          rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx; exact hslot.not_mem_of_some hdb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, d, s, r, hargs, hret, hor⟩
      subst os'
      refine ⟨rfl, LibGlobalsOk.congr_blocks hblks hlib, d, s, r, hargs, hret, hor.imp
        (fun ⟨h1, h2, hmu⟩ => ⟨h1, h2, ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩)
        (fun ⟨db, doff, hpt, hres⟩ => by
          subst hpt
          exact ⟨db, doff, rfl, hres.imp
            (fun ⟨hr0, iw_c, hiw_c, hfr, heff⟩ => ⟨hr0, iw_c, InflateStateInv.congr_all_blocks hblks hiw_c, hfr, heff.post_ext hle hblks⟩)
            (fun ⟨hne0, heff⟩ => ⟨hne0, heff.post_ext hle hblks⟩)⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, d, s, rfl, hd, hs⟩
      refine ⟨hslot.libGlobalsOk hlib, d, s, rfl,
        hd.imp id fun ⟨db, doff, hpt, ⟨_, _, dblk, hp2, hdb, h1, h2, h3⟩, hm0, hne⟩ => by
          subst hpt; cases hp2
          exact ⟨db, doff, rfl, ⟨db, doff, dblk, rfl, hslot.blocks_eq_of_some hdb, h1, h2, h3⟩, hm0, hne⟩,
        hs.imp id fun ⟨sb, soff, iw, hpt, ⟨_, _, sblk, hp2, hsb, h1, h2, h3⟩, hiw, hnot, hfr, hdisj⟩ => by
          subst hpt; cases hp2
          exact ⟨sb, soff, iw, rfl, ⟨sb, soff, sblk, rfl, hslot.blocks_eq_of_some hsb, h1, h2, h3⟩,
            hslot.inflateStateInv (by simp [hsb]) hiw, hnot, hfr, hdisj⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, d0, s0, rfl, hd0, _⟩ ⟨hos_a, hlib_a, d1, s1, r, hargs1, hret, hor⟩
      subst os'
      injection hargs1 with h1 h2; injection h2 with h2; subst h1 h2
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, d0, s0, r, rfl, hret, ?_⟩
      rcases hor with ⟨h1, h2, hmu⟩ | ⟨db, doff, rfl, hres⟩
      · exact Or.inl ⟨h1, h2, hslot.drop_memBlocksUnchanged hmu⟩
      · rcases hd0 with hbad | ⟨db', doff', hpt, ⟨_, _, dblk, hp2, hdb0, _⟩, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hp2
        have hnot_db := hslot.not_mem_of_some hdb0
        exact Or.inr ⟨db, doff, rfl, hres.imp
          (fun ⟨hr0, iw_c, hiw_c, hfr, heff⟩ =>
            ⟨hr0, iw_c, hslot.drop_inflateStateInv hstk hnot_db hiw_c,
              fun b hb => let ⟨hnm, hm0, hne_e, hne_d⟩ := hfr b hb
                have hnot_b : b ∉ bs := fun hm => by
                  obtain ⟨b0, hb0, _⟩ := hslot.is_stack b hm
                  rw [hb0] at hnm; simp at hnm
                ⟨by rw [← hslot.agree b hnot_b]; exact hnm, hm0, hne_e, hne_d⟩,
              heff.post_drop hslot (fun _ _ h => False.elim h)⟩)
          (fun ⟨hne0, heff⟩ => ⟨hne0, heff.post_drop hslot (fun _ _ h => False.elim h)⟩)⟩)
    (inflateCopy_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateCopy_contract`! -/
theorem inflateCopy_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateCopy_contract := by
  refine (inflateCopySpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateCopy rfl
    (fun p hp => by simp [inflateTU_fn_inflateCopy] at hp; rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨dest, src, rfl, _, _⟩ := argsWellTyped_2 hawt
      rcases hcp with ⟨hdest, hsrc⟩
      refine ⟨hInv.toLibGlobalsOk, dest, src, rfl, ?_, ?_⟩
      · rcases hdest with rfl | ⟨htc_d, _, _⟩
        · exact Or.inl rfl
        · rcases htc_d with ⟨db, doff, dblk, rfl, hdb, hdp, hdin, hdal⟩
          have htc_d' : TypedCell prog.tags m (.ptr db doff) (.structTy "z_stream_s") :=
            ⟨db, doff, dblk, rfl, hdb, hdp, hdin, hdal⟩
          obtain ⟨hm0, hne_e⟩ := zStream_cell_fresh_m0 h hInv htc_d'
          exact Or.inr ⟨db, doff, rfl, htc_d', hm0, hne_e⟩
      · rcases hsrc with rfl | ⟨⟨sb, so, rfl, hhas⟩, htc_s, _⟩
        · exact Or.inl rfl
        · obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
          cases sw with
          | deflate _ | inflateBack _ => cases hk
          | inflate iw =>
            refine Or.inr ⟨sb, so, iw, rfl, htc_s, hsw_inv, fun hm => hnot_sb (hsw_own sb hm), hfr,
              fun db doff hdp => ?_⟩
            subst hdp
            rcases hdest with hbad | ⟨_, hdisj_d, hsep_d⟩
            · cases hbad
            have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
            have hsep : SeparatedSlices (.ptr db doff) 112 (.ptr sb so) 112 := by
              simpa only [hsz] using hsep_d ((sb, so), .inflate) hhas
            have hdisj_ds : DisjointByteRanges db doff 112 sb so 112 := by
              simp only [SeparatedSlices] at hsep
              rcases hsep with h1 | h1 | h1
              · omega
              · omega
              · exact h1
            exact ⟨hdisj_ds, fun hm => hdisj_d db rfl (hsw_own db hm)⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨dest, src, rfl, _, _⟩ := argsWellTyped_2 hawt
  rcases hpo with ⟨hos_eq, _, d1, s1, r, hargs1, rfl, hor⟩
  subst os'
  injection hargs1 with h1 h2; injection h2 with h2; subst h1 h2
  rcases hor with ⟨rfl, hrm2, hmu⟩ | ⟨db, doff, rfl, hres⟩
  · have hrm2_bv : r = BitVec.ofInt 32 (-2) := BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hrm2]; decide)
    subst hrm2_bv
    refine ⟨.int .i32 _, C99.Proof.castVal_int_self m' .i32 _,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by simp [Zlib.Inflate.inflateCopy_contract],
      hInv.roExt (MemUnchanged.roExt hmu),
      fun _ => ⟨(fun _ h => by cases h), (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
  · rcases hcp.1 with hbad | ⟨htc_d, hdisj_d, hsep_d⟩
    · cases hbad
    have hdb_not_own : ¬ owned db := hdisj_d db rfl
    have hdo0 : 0 ≤ doff.toInt := by
      rcases htc_d with ⟨_, _, _, hpt, _, _, hin, _⟩; cases hpt; exact (inBounds_iff.mp hin).1
    have hsep112 : ∀ key k, (key, k) ∈ v.streams → SeparatedSlices (.ptr db doff) 112 (.ptr key.1 key.2) 112 := by
      intro key k hmem
      have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
      simpa only [hsz] using hsep_d (key, k) hmem
    rcases hres with ⟨hr0, iw_c, hiw_c, hfr, heff⟩ | ⟨hne0, heff⟩
    · have hr0_bv : r = 0 := BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hr0]; rfl)
      subst hr0_bv
      have heff0 : LocalEffect m m' os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)] (fun _ => False) (fun b => b ∈ iw_c.ownedList) (fun _ => False) := by
        simpa using heff
      obtain ⟨owned', hown_iff, hownf, hInv'⟩ :=
        ZlibInv.add_inflate_stream hInv hsep112 htc_d hdb_not_own hiw_c hfr heff0
      refine ⟨.int .i32 0, C99.Proof.castVal_int_self m' .i32 0,
        [(db, doff.toInt.toNat, doff.toInt.toNat + 112)], (fun _ => False), (fun b => b ∈ iw_c.ownedList), (fun _ => False),
        owned', v.addStream (.ptr db doff) .inflate,
        LocalEffect.to_osLocalEffect heff0,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h | h
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr db doff, .head _, rfl⟩))
          · exact False.elim h
          · exact False.elim h),
        (fun b ha => (hown_iff b).mpr (Or.inr ha)), hownf,
        by simp [Zlib.Inflate.inflateCopy_contract]; intro h0; exact False.elim (h0 rfl), hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨db, doff, rfl, hdo0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
    · have heff0 : LocalEffect m m' os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)] (fun _ => False) (fun _ => False) (fun _ => False) := by
        simpa using heff
      rcases htc_d with ⟨b_d, off_d, dblk, hpt_d, hdb0, hdp0, hin_d, _⟩
      injection hpt_d with h1 h2; subst b_d off_d
      have hdb_ne_e : db ≠ os.errnoBlk := hInv.ne_errno_of_inBounds hdb0 hin_d
        (by have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init hInv.toAllProps).sizeEq; omega)
      have hnd_v : StreamsDisjoint v := by rcases hInv with ⟨_, _, _, _, _, _, _, _, hnd, _⟩; exact hnd
      have hInv' : ZlibInv prog gEnv m0 os0 v owned m' os :=
        ZlibInv.mut_user_ranges (hmr_err := (errno_fp_single (mb := fun _ => False) hdb_ne_e id).1) hInv heff0
          (fun rg hrg => by simp at hrg; subst hrg; exact ⟨dblk, hdb0, hdp0⟩)
          (fun b hb => by rcases hb with ⟨rg, hrg, hrb⟩; simp at hrg; subst hrg; subst hrb; exact hdb_not_own)
          (fun key k hbk => Or.inr (by
            have hsep := hsep112 key k hbk
            have hko0 : 0 ≤ key.2.toInt := hnd_v.2.1 (key, k) hbk
            obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp (hInv.stream_blk_some hbk)
            obtain ⟨blk', hblk', hmeta, hbytes⟩ := OSLocalEffect.block_bytes_eq_on_range
              (LocalEffect.to_osLocalEffect heff0) hblk
              (lo := key.2.toInt.toNat) (hi := key.2.toInt.toNat + 112)
              (fun rg hrg hrb => by
                simp only [List.mem_singleton] at hrg; subst hrg; dsimp only at hrb ⊢
                simp only [SeparatedSlices, DisjointByteRanges] at hsep
                rcases hsep with h1 | h1 | h1 | h1 | h1
                · omega
                · omega
                · exact False.elim (h1 hrb)
                · exact Or.inl (by omega)
                · exact Or.inr (by omega))
              id id (hInv.stream_ne_errno hbk) (fun _ => rfl)
            exact readField?_zstream_protected_eq (zStreamLayoutOK_of_init h) hblk hblk' hmeta hko0 hbytes))
          (fun _ h => False.elim h)
      have hr_ne0 : Int32.ofBitVec r ≠ 0 := fun h0 => hne0 (by
        have hbv0 : r = 0 := congrArg Int32.toBitVec h0
        dsimp only [IntKind.bits] at *; rw [hbv0]; rfl)
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [(db, doff.toInt.toNat, doff.toInt.toNat + 112)], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff0,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h | h
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr db doff, .head _, rfl⟩))
          · exact False.elim h
          · exact False.elim h),
        (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
        by simp [Zlib.Inflate.inflateCopy_contract, hr_ne0], hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨db, doff, rfl, hdo0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩


end Zlib.Proof.InflateCopy
