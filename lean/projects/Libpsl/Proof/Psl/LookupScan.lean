import Libpsl
import Libpsl.Contract
import Libpsl.Proof.Spec
import SepLogic.Struct
import SepLogic.Run

/-! The source-level proof state for the leading suffix label scan. -/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec Lean Elab Tactic Meta
open scoped SepLogic.Stepper

private abbrev entryT : CTy := Libpsl.Contract.entryTy
abbrev strP : CTy := .ptr (.const_ (.int .i8))
private abbrev pslP : CTy := .ptr (.const_ (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")))

/-- Entry facts needed by the source scan: the context value, the input buffer
span, and the maximum extent of that span. The heaplet is empty; callers supply
the readable bytes in the read-only frame. -/
structure LookupSuffixScanG where
  pb : BlockId
  po : Int64
  b : BlockId
  o : Int
  len : Nat

/-- Initialized caller-owned bytes in a half-open interval. -/
def LookupSuffixFSpan (F : PMem) (b : BlockId) (first stop : Nat) : Prop :=
  first ≤ stop ∧ ∃ blk, F b = some blk ∧ stop ≤ blk.size ∧
    ∀ i, first ≤ i → i < stop → ∃ x : UInt8, blk.bytes i = .byte x

/-- Turn the internal contract's read-only frame fact into the byte-buffer fact
used by the source-level pointer and dereference rules. -/
theorem LookupSuffixFSpan.roByteBuf {m : Mem} {atoms : List HProp} {F : PMem}
    {b : BlockId} {lo hi : Nat} (hspan : LookupSuffixFSpan F b lo hi)
    (hS : St m atoms F) : VCGen.ROByteBuf m b lo hi := by
  obtain ⟨hlo, blk, hF, hsize, hread⟩ := hspan
  have hmem := hS.frame_block hF
  refine ⟨blk, hmem, by omega, by omega, ?_⟩
  intro i hil hih
  exact hread i hil hih

/-- Internal entry contract for `lookup_suffix`. Its parameter and read-only
facts are deliberately limited to the source-level prefix shared by both
lookup backends; a later strengthened spec can add the context invariant. -/
def lookupSuffixScanSpec : FnSpec where
  paramTys := [pslP, strP, .typedef "size_t" (.int .u64), .int .i32]
  retTy := .int .i32
  ghost := LookupSuffixScanG
  pre := fun g args h =>
    (∃ n ty, args = [.ptr g.pb g.po, .ptr g.b (Int64.ofInt g.o), .int .u64 n, .int .i32 ty] ∧
      0 ≤ g.o ∧ g.o + n.toNat ≤ g.len) ∧ sepList [] h
  ro := fun g _ F => LookupSuffixFSpan F g.b g.o.toNat (g.o.toNat + g.len)
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- The scalar fields of a local `psl_entry_t`; the inline label buffer is not tracked as a cell. -/
def ruleLayout : SLayout where
  size := 144
  align := 8
  cells := [("label", 128, strP), ("length", 136, .int .u16),
    ("nlabels", 138, .int .u8), ("flags", 139, .int .u8)]

set_option linter.unusedSimpArgs false in
theorem rule_label_layout (tags : TypeEnv) : fieldLayout? tags entryT "label" = some (128, strP) := by simp [fieldLayout?, entryT, Libpsl.Contract.entryTy, CTy.unqual, findStructField, sizeofTy, sizeofAux, alignofTy, alignofAux, sizeofStructFields, alignofFields, CTy.bitWidth?, memberBit, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

set_option linter.unusedSimpArgs false in
theorem rule_length_layout (tags : TypeEnv) : fieldLayout? tags entryT "length" = some (136, .int .u16) := by simp [fieldLayout?, entryT, Libpsl.Contract.entryTy, CTy.unqual, findStructField, sizeofTy, sizeofAux, alignofTy, alignofAux, sizeofStructFields, alignofFields, CTy.bitWidth?, memberBit, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

set_option linter.unusedSimpArgs false in
theorem rule_nlabels_layout (tags : TypeEnv) : fieldLayout? tags entryT "nlabels" = some (138, .int .u8) := by simp [fieldLayout?, entryT, Libpsl.Contract.entryTy, CTy.unqual, findStructField, sizeofTy, sizeofAux, alignofTy, alignofAux, sizeofStructFields, alignofFields, CTy.bitWidth?, memberBit, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

/-- The scalar state of `suffix` at a label-loop head. -/
structure SuffixScan (b : BlockId) (o : Int) (len : BitVec 64) where
  pos : Int
  count : BitVec 8
  fields : String → Option Val
  lo : o ≤ pos
  hi : pos ≤ o + len.toNat
  label : fields "label" = some (.ptr b (Int64.ofInt o))
  length : fields "length" = some (.int .u16 (BitVec.ofNat 16 len.toNat))
  nlabels : fields "nlabels" = some (.int .u8 count)

/-- Match the target loop head and let the invariant close it instead of unrolling. -/
elab "suffix_scan_fail_at_store" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let args := target.getAppArgs
  if target.isAppOf ``C99.Logic.SafeN && args.size == 5 then
    let state ← whnf args[4]!
    if state.isAppOf ``C99.Sem.RunState.running then
      let ctrl ← whnf state.getAppArgs[0]!
      if ctrl.isAppOf ``C99.Sem.Control.expr then
        let es ← whnf ctrl.getAppArgs[0]!
        if es.isAppOf ``C99.Sem.ExprState.ret || es.isAppOf ``C99.Sem.ExprState.eval then
          let frameIx := if es.isAppOf ``C99.Sem.ExprState.ret then 1 else 2
          let frames ← whnf es.getAppArgs[frameIx]!
          if frames.isAppOf ``List.cons then
            let frame ← whnf frames.getAppArgs[0]!
            if frame.isAppOf ``C99.Sem.ExprFrame.assignRhsF then
              let off ← whnf frame.getAppArgs[2]!
              if (← isDefEq off (toExpr (Int64.ofInt 128))) ||
                 (← isDefEq off (toExpr (Int64.ofInt 136))) ||
                 (← isDefEq off (toExpr (Int64.ofInt 138))) then
                throwError "suffix scan field store"

elab "suffix_scan_fail_at_head" : tactic => withMainContext do
  let g := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := g.getAppArgs
  if g.isAppOf ``C99.Logic.SafeN && args.size == 5 then
    let s ← whnf args[4]!
    if s.isAppOf ``C99.Sem.RunState.running then
      let ctrl ← whnf s.getAppArgs[0]!
      if ctrl.isAppOf ``C99.Sem.Control.expr then
        let es ← whnf ctrl.getAppArgs[0]!
        let ctx ← whnf ctrl.getAppArgs[1]!
        if ctx.isAppOf ``C99.Sem.ExprCtx.forCond && es.isAppOf ``C99.Sem.ExprState.eval then
          let fs ← whnf es.getAppArgs[2]!
          if fs.isAppOf ``List.nil then
            if ← isDefEq es.getAppArgs[1]! ctx.getAppArgs[0]! then
              throwError "suffix scan loop head"

macro "suffix_scan_step" : tactic => `(tactic| (suffix_scan_fail_at_store; suffix_scan_fail_at_head; c_logic_step))
macro "suffix_scan_steps" : tactic => `(tactic| repeat suffix_scan_step)
macro "suffix_scan_run" : tactic => `(tactic| repeat (any_goals suffix_scan_step))
set_option hygiene false in
macro "suffix_scan_continue" a:term:max : tactic => `(tactic| c_safe_continue $a)

set_option hygiene false in
section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- The source assignment `suffix.label = label` stores through the real scalar field at byte 128. -/
theorem suffix_label_write {n : Nat} {b : BlockId} {kd : AllocKind}
    {vals : String → Option Val} {i : Nat} {atoms : List HProp} {F : PMem}
    {value : Val} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (sobj prog.tags kd b ruleLayout vals))
    (hmods : mods.conflicts b (Int64.ofInt 128) (sizeofTy prog.tags strP) = false)
    (hcast : castVal m strP value = some value)
    (hk : ∀ m', St m' (replaceAt atoms i
      (sobj prog.tags kd b ruleLayout (setFld vals "label" (some value)))) F →
      SafeN prog cfg ext n (.running
        (.expr (.ret (.rval value strP) fs) ctx
          (⟨b, Int64.ofInt 128, sizeofTy prog.tags strP⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n (.running
      (.expr (.ret (.rval value strP) (.assignRhsF .eq b (Int64.ofInt 128) strP :: fs))
        ctx mods) env blks m os k) := by
  apply SafeN.cell_assign (hoff := rfl) hS hi (hc := rfl) (hlty := rfl) (hnc := rfl)
    hmods hcast hk

/-- The source assignment `suffix.length = length` stores the truncated 16-bit field. -/
theorem suffix_length_write {n : Nat} {b : BlockId} {kd : AllocKind}
    {vals : String → Option Val} {i : Nat} {atoms : List HProp} {F : PMem}
    {valueTy : CTy} {value cv : Val} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (sobj prog.tags kd b ruleLayout vals))
    (hmods : mods.conflicts b (Int64.ofInt 136) (sizeofTy prog.tags (.int .u16)) = false)
    (hcast : castVal m (.int .u16) value = some cv)
    (hk : ∀ m', St m' (replaceAt atoms i
      (sobj prog.tags kd b ruleLayout (setFld vals "length" (some cv)))) F →
      SafeN prog cfg ext n (.running
        (.expr (.ret (.rval cv (.int .u16)) fs) ctx
          (⟨b, Int64.ofInt 136, sizeofTy prog.tags (.int .u16)⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n (.running
      (.expr (.ret (.rval value valueTy) (.assignRhsF .eq b (Int64.ofInt 136) (.int .u16) :: fs))
        ctx mods) env blks m os k) := by
  apply SafeN.cell_assign (hoff := rfl) hS hi (hc := rfl) (hlty := rfl) (hnc := rfl)
    hmods hcast hk

/-- The source assignment initializes `suffix.nlabels` to one. -/
theorem suffix_nlabels_write {n : Nat} {b : BlockId} {kd : AllocKind}
    {vals : String → Option Val} {i : Nat} {atoms : List HProp} {F : PMem}
    {valueTy : CTy} {value cv : Val} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (sobj prog.tags kd b ruleLayout vals))
    (hmods : mods.conflicts b (Int64.ofInt 138) (sizeofTy prog.tags (.int .u8)) = false)
    (hcast : castVal m (.int .u8) value = some cv)
    (hk : ∀ m', St m' (replaceAt atoms i
      (sobj prog.tags kd b ruleLayout (setFld vals "nlabels" (some cv)))) F →
      SafeN prog cfg ext n (.running
        (.expr (.ret (.rval cv (.int .u8)) fs) ctx
          (⟨b, Int64.ofInt 138, sizeofTy prog.tags (.int .u8)⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n (.running
      (.expr (.ret (.rval value valueTy) (.assignRhsF .eq b (Int64.ofInt 138) (.int .u8) :: fs))
        ctx mods) env blks m os k) := by
  apply SafeN.cell_assign (hoff := rfl) hS hi (hc := rfl) (hlty := rfl) (hnc := rfl)
    hmods hcast hk

/-- Typed source rule for `suffix.length = length`, with the precise source-width
right-hand side and the resulting 16-bit value. -/
theorem suffix_length_write_typed {n : Nat} {b : BlockId} {kd : AllocKind}
    {vals : String → Option Val} {i : Nat} {atoms : List HProp} {F : PMem}
    {len : BitVec IntKind.u64.bits} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (sobj prog.tags kd b ruleLayout vals))
    (hmods : mods.conflicts b (Int64.ofInt 136) (sizeofTy prog.tags (.int .u16)) = false)
    (hk : ∀ m', St m' (replaceAt atoms i (sobj prog.tags kd b ruleLayout
      (setFld vals "length" (some (.int .u16 (BitVec.setWidth IntKind.u16.bits len)))))) F →
      SafeN prog cfg ext n (.running (.expr
        (.ret (.rval (.int .u16 (BitVec.setWidth IntKind.u16.bits len)) (.int .u16)) fs) ctx
        (⟨b, Int64.ofInt 136, sizeofTy prog.tags (.int .u16)⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n (.running (.expr
      (.ret (.rval (.int .u64 len) (.int .u64))
        (.assignRhsF .eq b (Int64.ofInt 136) (.int .u16) :: fs)) ctx mods)
      env blks m os k) := by
  have htrunc : BitVec.ofInt IntKind.u16.bits (len.toNat : Int) = BitVec.setWidth IntKind.u16.bits len := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth]
    rfl
  apply SafeN.cell_assign (hoff := rfl) (f := "length") (cty := .int .u16) hS hi
    (hc := by simp [ruleLayout, SLayout.cellAt, cellAtList])
    (hlty := rfl) (hnc := rfl) hmods
    (hcast := by
      rw [castVal_int]
      simp only [ofIntCast, IntKind.signed]
      exact congrArg some (congrArg (Val.int .u16) htrunc)) hk

/-- Typed source rule for `suffix.nlabels = 1`, preserving the source's promoted
32-bit literal and the resulting 8-bit scalar. -/
theorem suffix_nlabels_write_typed {n : Nat} {b : BlockId} {kd : AllocKind}
    {vals : String → Option Val} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (sobj prog.tags kd b ruleLayout vals))
    (hmods : mods.conflicts b (Int64.ofInt 138) (sizeofTy prog.tags (.int .u8)) = false)
    (hk : ∀ m', St m' (replaceAt atoms i (sobj prog.tags kd b ruleLayout
      (setFld vals "nlabels" (some (.int .u8 (BitVec.ofNat 8 1)))))) F →
      SafeN prog cfg ext n (.running (.expr
        (.ret (.rval (.int .u8 (BitVec.ofNat 8 1)) (.int .u8)) fs) ctx
        (⟨b, Int64.ofInt 138, sizeofTy prog.tags (.int .u8)⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n (.running (.expr
      (.ret (.rval (.int .i32 (BitVec.ofNat 32 1)) (.int .i32))
        (.assignRhsF .eq b (Int64.ofInt 138) (.int .u8) :: fs)) ctx mods)
      env blks m os k) := by
  apply SafeN.cell_assign (hoff := rfl) (f := "nlabels") (cty := .int .u8) hS hi
    (hc := by simp [ruleLayout, SLayout.cellAt, cellAtList])
    (hlty := rfl) (hnc := rfl) hmods
    (hcast := by rfl) hk

end

set_option hygiene false in
macro "suffix_scan_store_step" : tactic =>
  `(tactic| suffix_scan_fail_at_head <;> (try simp [ruleLayout, Libpsl.Contract.entryTy, sizeofTy, sizeofAux,
    alignofTy, alignofAux, sizeofStructFields, alignofFields, CTy.bitWidth?, memberBit, alignUp,
    IntKind.align, IntKind.bytes, IntKind.bits]) <;> apply Libpsl.Proof.Psl.suffix_label_write (hS := hS) (i := 1) (kd := .stack) (vals := fun _ => none)
      (hi := by simp [nth?]) (hmods := by rfl) (hcast := C99.Proof.castVal_ptr_ptr _ _ _ _) <;> try assumption)

set_option hygiene false in
macro "suffix_scan_length_store_step" : tactic =>
  `(tactic| (try simp [ruleLayout, Libpsl.Contract.entryTy, sizeofTy, sizeofAux, alignofTy,
    alignofAux, sizeofStructFields, alignofFields, CTy.bitWidth?, memberBit, alignUp,
    IntKind.align, IntKind.bytes, IntKind.bits]) <;> apply Libpsl.Proof.Psl.suffix_length_write_typed
    (hS := hS) (i := 1) (kd := .stack)
    (vals := setFld (fun _ => none) "label" (some (.ptr g.b (Int64.ofInt g.o))))
    (hi := by simp [nth?, replaceAt]) (hmods := by rfl))

set_option hygiene false in
macro "suffix_scan_nlabels_store_step" : tactic =>
  `(tactic| (try simp [ruleLayout, Libpsl.Contract.entryTy, sizeofTy, sizeofAux, alignofTy,
    alignofAux, sizeofStructFields, alignofFields, CTy.bitWidth?, memberBit, alignUp,
    IntKind.align, IntKind.bytes, IntKind.bits]) <;> apply Libpsl.Proof.Psl.suffix_nlabels_write_typed
    (hS := hS) (i := 1) (kd := .stack)
    (vals := setFld
      (setFld (fun _ => none) "label" (some (.ptr g.b (Int64.ofInt g.o))))
      "length" (some (.int .u16 (BitVec.setWidth IntKind.u16.bits len))))
    (hi := by simp [nth?, replaceAt]) (hmods := by rfl))

macro "suffix_scan_store_steps" : tactic => `(tactic| suffix_scan_store_step)

set_option hygiene false in
elab "scan_suffix_labels" : tactic => do
  evalTactic (← `(tactic| refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_))
  evalTactic (← `(tactic| intro m₁ hS))
  evalTactic (← `(tactic| have keyBuf := harr.roByteBuf hS))
  evalTactic (← `(tactic| suffix_scan_steps))
  evalTactic (← `(tactic| have hSuffixObj := St.slot_as_sobj (tags := prog.tags) (hS := hS) (i := 1) (kd := .stack)
      (b := m₁.nextBlock) (ty := Libpsl.Contract.entryTy) (L := ruleLayout)
      (hi := by simp [nth?, Libpsl.Contract.entryTy])
      (by simp [ruleLayout, Libpsl.Contract.entryTy, sizeofTy, sizeofAux, alignofTy, alignofAux,
        sizeofStructFields, alignofFields, CTy.bitWidth?, memberBit, alignUp,
        IntKind.align, IntKind.bytes, IntKind.bits])
      (by simp [ruleLayout, Libpsl.Contract.entryTy, sizeofTy, sizeofAux, alignofTy, alignofAux,
        sizeofStructFields, alignofFields, CTy.bitWidth?, memberBit, alignUp,
        IntKind.align, IntKind.bytes, IntKind.bits])
      (by decide)))
  evalTactic (← `(tactic| clear hS))
  evalTactic (← `(tactic| have hS := hSuffixObj))
  evalTactic (← `(tactic| dsimp only [replaceAt] at hS))
  evalTactic (← `(tactic| suffix_scan_store_steps))
  evalTactic (← `(tactic| clear hS))
  evalTactic (← `(tactic| intro m₂ hS))
  evalTactic (← `(tactic| suffix_scan_steps))
  evalTactic (← `(tactic| suffix_scan_length_store_step))
  evalTactic (← `(tactic| clear hS))
  evalTactic (← `(tactic| intro m₃ hS))
  evalTactic (← `(tactic| suffix_scan_steps))
  evalTactic (← `(tactic| suffix_scan_nlabels_store_step))
  evalTactic (← `(tactic| clear hS))
  evalTactic (← `(tactic| intro m₄ hS))
  evalTactic (← `(tactic| suffix_scan_steps))
  evalTactic (← `(tactic| c_safe_loop (fun (a : SuffixScan b o len) =>
      [slot _ _ _ _ (some (.ptr b (Int64.ofInt a.pos))), sobj _ _ _ ruleLayout a.fields,
       slot _ _ _ _ (some (.int .i32 ty)), slot _ _ _ _ (some (.int .u64 len)),
       slot _ _ _ _ (some (.ptr b (Int64.ofInt o))), slot _ _ _ _ (some (.ptr pb po))])
      ⟨o, 1, setFld
        (setFld
          (setFld (fun _ => none) "label" (some (.ptr b (Int64.ofInt o))))
          "length" (some (.int .u16 (BitVec.setWidth IntKind.u16.bits len)) ))
        "nlabels" (some (.int .u8 1)), Int.le_refl _, by omega,
        by simp [setFld],
        by
          simp [setFld]
          apply congrArg (Val.int .u16)
          apply BitVec.eq_of_toNat_eq
          rfl,
        by rfl⟩))
  evalTactic (← `(tactic| obtain ⟨q, count, vals, hlo, hhi, hlabel, hlength, hcount⟩ := a))
  evalTactic (← `(tactic| dsimp only at hS))
  evalTactic (← `(tactic| c_safe_run <;> try c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)))
  evalTactic (← `(tactic| all_goals
    obtain ⟨blk, hblk, _, hbound, _⟩ := harr.roByteBuf hS
    have hadd : applyBinary strictPointerConfig prog.tags m .add
        (.ptr b (Int64.ofInt o)) strP (.int .u64 len) (.int .u64) =
        some (.ptr b (Int64.ofInt (o + len.toNat)), strP) := by
      simp [applyBinary, Sem.evalPtrAdd, hblk, hbound, strP, Int64.toInt_ofInt]
    apply SafeN.of_exprPure (h := by simp [stepExprPure, hadd])
    c_safe_run))
  evalTactic (← `(tactic| ·
    have hsum : -2147483648 ≤ (count.toNat : Int) + 1 ∧ (count.toNat : Int) + 1 ≤ 2147483647 := by
      have ht := count.isLt
      change count.toNat < 256 at ht
      omega
    apply SafeN.cell_inc_dec_converted (hS := hS) (hv := hcount) (o := 138) (i := 1) (hk := ?_)
        (nv := .int .i32 (BitVec.ofInt 32 ((count.toNat : Int) + 1))) (nty := .int .i32)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact applyBinary_i32_arith rfl rfl rfl (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) rfl hsum
    · trivial
    · exact .inr ⟨rfl, rfl⟩
    intro m' hS
    suffix_scan_run
    let nv := canonVal (.int .u8) (.int .i32 (BitVec.ofInt 32 ((count.toNat : Int) + 1)))
    suffix_scan_continue ⟨q+1, _, setFld vals "nlabels" (some nv), by omega, by omega,
      by simpa [setFld] using hlabel, by simpa [setFld] using hlength, rfl⟩))
  evalTactic (← `(tactic| · suffix_scan_continue ⟨q+1, count, vals, by omega, by omega, hlabel, hlength, hcount⟩))

end Libpsl.Proof.Psl
