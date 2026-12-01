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
private abbrev strP : CTy := .ptr (.const_ (.int .i8))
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

macro "suffix_scan_step" : tactic => `(tactic| (suffix_scan_fail_at_head; c_logic_step))
macro "suffix_scan_steps" : tactic => `(tactic| repeat suffix_scan_step)
macro "suffix_scan_run" : tactic => `(tactic| repeat (any_goals suffix_scan_step))
macro "suffix_scan_pick_all" : tactic => `(tactic| repeat (first | exact Pick.nil | (apply Pick.cons; c_nth)))

set_option hygiene false in
macro "suffix_scan_continue" a:term:max : tactic =>
  `(tactic| exact ih $a _ _ (St.pick_all hS (by suffix_scan_pick_all)))

set_option hygiene false in
section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- The source assignment `suffix.label = label` stores through the real scalar field at byte 128. -/
theorem suffix_label_write {n : Nat} {b : BlockId} {kd : AllocKind}
    {vals : String → Option Val} {i : Nat} {atoms : List HProp} {F : PMem}
    {value cv : Val} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (sobj prog.tags kd b ruleLayout vals))
    (hmods : mods.conflicts b (Int64.ofInt 128) (sizeofTy prog.tags strP) = false)
    (hcast : castVal m strP value = some cv)
    (hk : ∀ m', St m' (replaceAt atoms i
      (sobj prog.tags kd b ruleLayout (setFld vals "label" (some cv)))) F →
      SafeN prog cfg ext n (.running
        (.expr (.ret (.rval cv strP) fs) ctx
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

end

macro "suffix_scan_loop" I:term:max a:term:max : tactic =>
  `(tactic| (apply SafeN.whileCond_of_forCond
             first
               | refine SafeN.loop_head_inv $I (fun _ _ => rfl) ?_ $a _ _ hS
             clear hS
             intro _ hle ih a _ _ hS
             replace hk := fun rv m' os' h' hq hH' => SafeN.le hle (hk rv m' os' h' hq hH')))

set_option hygiene false in
macro "scan_suffix_labels" : tactic =>
  `(tactic| (
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m₁ hS
    have keyBuf := harr.roByteBuf hS
    suffix_scan_steps
    suffix_scan_loop (fun (a : SuffixScan b o len) =>
      [slot _ _ _ _ (some (.ptr b (Int64.ofInt a.pos))), sobj _ _ _ ruleLayout a.fields,
       slot _ _ _ _ (some (.int .i32 ty)), slot _ _ _ _ (some (.int .u64 len)),
       slot _ _ _ _ (some (.ptr b (Int64.ofInt o))), slot _ _ _ _ (some (.ptr pb 0))])
      ⟨o, 1, _, Int.le_refl _, by omega, rfl, rfl, rfl⟩
    obtain ⟨q, count, vals, hlo, hhi, hlabel, hlength, hcount⟩ := a
    dsimp only at hS
    suffix_scan_run <;> try c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · have hsum : -2147483648 ≤ (count.toNat : Int) + 1 ∧ (count.toNat : Int) + 1 ≤ 2147483647 := by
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
        by simpa [setFld] using hlabel, by simpa [setFld] using hlength, rfl⟩
    · suffix_scan_continue ⟨q+1, count, vals, by omega, by omega, hlabel, hlength, hcount⟩))

end Libpsl.Proof.Psl
