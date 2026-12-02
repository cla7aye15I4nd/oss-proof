import Zstd.Safety
import C99.Proof.InitNames
import VCGen.Stateless
import VCGen.LocalEffect
namespace Zstd.Proof
open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Zstd.Spec Zstd.Common
private abbrev FlagPost (x : BitVec 64) (m : Mem) (_ : OSState) (_ : List Val)
    (rv : Val) (m' : Mem) (_ : OSState) :=
  (∃ r, rv = .int .u32 r ∧ ErrorFlag ⟨x⟩ ⟨r⟩) ∧
    m.nextBlock ≤ m'.nextBlock ∧ ∀ b, m'.blocks b = m.blocks b

private theorem flag_body (prog : Prog) (x : BitVec 64)
    (tag : enumConst? prog.tags "ZSTD_error_maxCode" = some 120)
    (lookup : (prog.fnStatics "ERR_isError" ++ prog.globalEnv).lookup "ZSTD_error_maxCode" = none) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) commonTU_fn_ERR_isError
      (annotateCStmt {} commonTU_fn_ERR_isError.body) (fun _ _ args => args = [.int .u64 x])
      (FlagPost x) := by
  intro m os args _ _ ha
  subst args
  dsimp only [commonTU_fn_ERR_isError, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  rw [lookup, tag]
  vc_unfold
  refine ⟨(by intro h; cases h), by decide, ?_⟩
  -- The negative maximum error code converts to 2^64 - 120 in size_t.
  change True ∧ vcCast m (.int .u32)
    (.int .i32 (if decide ((18446744073709551496 : Int) < ((BitVec.ofInt 64 (x.toNat : Int)).toNat : Int)) then 1 else 0)) _
  refine ⟨trivial, ?_⟩
  have same : BitVec.ofInt 64 (x.toNat : Int) = x := by simp
  rw [same]
  by_cases h : 18446744073709551496 < x.toNat
  · have hz : (18446744073709551496 : Int) < (x.toNat : Int) := by omega
    simp only [hz, decide_true, ↓reduceIte]
    refine ⟨⟨1, rfl, ?_⟩, Nat.le_refl _, fun _ => rfl⟩
    change (1 : UInt32) = if (0 - 120 : UInt64) < (⟨x⟩ : UInt64) then 1 else 0
    exact (ite_eq_left h).symm
  · have hz : ¬ (18446744073709551496 : Int) < (x.toNat : Int) := by omega
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨0, rfl, ?_⟩, Nat.le_refl _, fun _ => rfl⟩
    change (0 : UInt32) = if (0 - 120 : UInt64) < (⟨x⟩ : UInt64) then 1 else 0
    exact (ite_eq_right h).symm
private noncomputable def flagSpec {prog : Prog} (x : BitVec 64)
    (hf : prog.fns "ERR_isError" = some commonTU_fn_ERR_isError)
    (tag : enumConst? prog.tags "ZSTD_error_maxCode" = some 120)
    (lookup : (prog.fnStatics "ERR_isError" ++ prog.globalEnv).lookup "ZSTD_error_maxCode" = none) :
    CallSpec prog strict Libc.ExtStep :=
  CallSpec.of_vcFn_local (SpecEnv.empty prog strict Libc.ExtStep) commonTU_fn_ERR_isError _
    (fun _ _ args => args = [.int .u64 x]) (FlagPost x) hf (erase_annotateCStmt {} _)
    (by intro p hp; change p ∈ [_] at hp; rw [List.mem_singleton] at hp; subst p; rfl) (Or.inl rfl)
    (fun hle eq h => ⟨h.1, Nat.le_trans h.2.1 hle, fun b => (eq b).trans (h.2.2 b)⟩)
    (fun _ hp => hp)
    (fun _ _ h => ⟨h.2.1, fun b _ blk live _ => (h.2.2 b).trans live,
      fun b blk live kind => ⟨blk, (h.2.2 b).trans live, kind⟩⟩)
    (fun {mc m ma} {os os'} {args} {rv} {bs} slot _ h => ⟨h.1, Nat.le_trans slot.next_le h.2.1, fun b => by
      by_cases inside : b ∈ bs
      · rw [dropBlks_blocks_mem _ _ inside, slot.abs_clean b inside]
      · rw [dropBlks_blocks_not_mem _ _ inside, h.2.2 b, slot.agree b inside]⟩)
    (flag_body prog x tag lookup)

private noncomputable def flagEnv {prog : Prog} (x : BitVec 64)
    (hf : prog.fns "ERR_isError" = some commonTU_fn_ERR_isError)
    (tag : enumConst? prog.tags "ZSTD_error_maxCode" = some 120)
    (lookup : (prog.fnStatics "ERR_isError" ++ prog.globalEnv).lookup "ZSTD_error_maxCode" = none) :
    SpecEnv prog strict Libc.ExtStep
  | "ERR_isError" => some (flagSpec x hf tag lookup)
  | _ => none

private theorem public_body (prog : Prog) (x : BitVec 64) (hf tag lookup)
    (hp : prog.fnProtos "ERR_isError" = some (commonTU_fn_ERR_isError.retTy,
      commonTU_fn_ERR_isError.params.map (·.ty), false))
    (noEnum : enumConst? prog.tags "ERR_isError" = none)
    (symbol : (prog.fnStatics "ZSTD_isError" ++ prog.globalEnv).lookup "ERR_isError" = none) :
    vcFn prog strict (flagEnv (prog := prog) x hf tag lookup) commonTU_fn_ZSTD_isError
      (annotateCStmt {} commonTU_fn_ZSTD_isError.body) (fun _ _ args => args = [.int .u64 x])
      (FlagPost x) := by
  intro m os args _ _ ha
  subst args
  dsimp only [commonTU_fn_ZSTD_isError, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil]
  vc_unfold
  vc_unfold
  rw [symbol, noEnum, hp]
  simp only [Option.map_some, flagEnv]
  vc_unfold
  vc_unfold
  refine ⟨rfl, rfl, rfl, rfl, (by intro h; cases h), ?_⟩
  have castArgs : coerceCallArgs m (flagSpec x hf tag lookup).paramTys false
      [(.int .u64 x, .int .u64)] = some [.int .u64 x] := by
    change coerceCallArgs m [.typedef "size_t" (.int .u64)] false _ = _
    simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast,
      IntKind.signed, IntKind.bits]
  rw [show (flagSpec x hf tag lookup).variadic = false from rfl, castArgs]
  refine ⟨rfl, ?_⟩
  intro rv m' os' post
  change FlagPost x m os [.int .u64 x] rv m' os' at post
  obtain ⟨⟨r, rfl, value⟩, next, blocks⟩ := post
  vc_unfold
  exact ⟨⟨r, by simp, value⟩, next, blocks⟩

theorem errorFlag_call {gb sb str eb prog env m0 os0}
    (init : initProg Zstd.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0 ZSTD_isError_contract := by
  have link := initProg_progOfTUs init
  have helper : prog.fns "ERR_isError" = some commonTU_fn_ERR_isError := by rw [link.2.1]; rfl
  have tag : enumConst? prog.tags "ZSTD_error_maxCode" = some 120 := by rw [link.1]; cbv
  have lookup := initProg_lookup_none "ERR_isError" "ZSTD_error_maxCode" init
    (by decide) (by decide) (by cbv)
  have fn : prog.fns "ZSTD_isError" = some commonTU_fn_ZSTD_isError := by rw [link.2.1]; rfl
  have sig : prog.fnProtos "ZSTD_isError" = some (commonTU_fn_ZSTD_isError.retTy,
      commonTU_fn_ZSTD_isError.params.map (·.ty), false) := by rw [link.2.2.1]; rfl
  intro m os args _ len typed _
  obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from len)
  obtain ⟨x, rfl⟩ := typed _ _ (List.Mem.head (as := []))
  have start : ∃ s, callState prog env m os "ZSTD_isError" [.int .u64 x] = some s := by
    unfold callState
    rw [sig]
    exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := start
  have body := public_body prog x helper tag lookup (by rw [link.2.2.1]; rfl) (by rw [link.1]; cbv)
    (initProg_lookup_none _ _ init (by decide) (by decide) (by cbv))
  have wp := WPTerm.callState_of_vcFn (fn := commonTU_fn_ZSTD_isError) (post := FlagPost x)
    fn sig rfl (erase_annotateCStmt {} _)
    (by intro p hp; change p ∈ [_] at hp; rw [List.mem_singleton] at hp; subst p; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => by obtain ⟨r, ret, _⟩ := h.1; exact ⟨r, ret⟩⟩)
    (fun _ _ _ _ _ _ _ hle eq h => ⟨h.1, Nat.le_trans h.2.1 hle, fun b => (eq b).trans (h.2.2 b)⟩)
    body rfl (by intro pv h; change pv ∈ [_] at h; rw [List.mem_singleton] at h; subst pv; exact ⟨x, rfl⟩) rfl hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨⟨r, rfl, flag⟩, _, blocks⟩ := wp.post hr
  exact ⟨⟨r, rfl⟩, flag, FramePreserved.of_unchanged fun b _ => blocks b⟩

end Zstd.Proof
