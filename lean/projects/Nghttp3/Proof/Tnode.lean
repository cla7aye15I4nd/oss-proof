import Nghttp3.Code.lib.«nghttp3_tnode.c»
import Nghttp3.Proof.PqOps
import SepLogic.PCM.AutoPCM

/-!
# `SepLogic.PCM` Verification of `lib/nghttp3_tnode.c`

Composes with `Nghttp3.Proof.Pq` and `Nghttp3.Proof.PqOps` (`PqLayout`) to prove:

1. `nghttp3_tnode_free` (`tnodeFreeSpec`, `tnode_free_body`)
2. `nghttp3_tnode_is_scheduled` (`tnodeIsScheduledSpec`, `tnode_is_scheduled_body`)
-/

namespace Nghttp3.Proof.Tnode

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Tnode Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.Ringbuf
open Nghttp3.Proof.Pq Nghttp3.Proof.PqOps

/-! ## 1. Types, Struct Layout, and Predicates -/

abbrev tnodeTy : CTy := .typedef "nghttp3_tnode" (.structTy "nghttp3_tnode")
abbrev priTTy : CTy := .typedef "nghttp3_pri" (.structTy "nghttp3_pri")
abbrev u32TTy : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
abbrev u64TTy : CTy := .typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))
abbrev i64TTy : CTy := .typedef "int64_t" (.typedef "__int64_t" (.int .i64))
abbrev u8TTy : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))

def pqBadIndex : BitVec 64 := BitVec.ofNat 64 18446744073709551615

/-- Field layouts for `nghttp3_tnode` (32B), `nghttp3_pri` (8B), and `nghttp3_pq_entry` (8B). -/
structure TnodeLayout (tags : TypeEnv) : Prop where
  pqL : PqLayout tags
  hPe : fieldLayout? tags (.structTy "nghttp3_tnode") "pe" = some (0, pqEntryTy)
  hId : fieldLayout? tags (.structTy "nghttp3_tnode") "id" = some (8, i64TTy)
  hCycle : fieldLayout? tags (.structTy "nghttp3_tnode") "cycle" = some (16, u64TTy)
  hPri : fieldLayout? tags (.structTy "nghttp3_tnode") "pri" = some (24, priTTy)
  hUrg : fieldLayout? tags (.structTy "nghttp3_pri") "urgency" = some (0, u32TTy)
  hInc : fieldLayout? tags (.structTy "nghttp3_pri") "inc" = some (4, u8TTy)
  hOffPe : memberPath? tags tnodeTy ["pe"] = some (0, pqEntryTy)

theorem TnodeLayout.peTy {tags : TypeEnv} (L : TnodeLayout tags) :
    fieldLayout? tags tnodeTy "pe" = some (0, pqEntryTy) := by
  simpa [fieldLayout?, CTy.unqual, tnodeTy] using L.hPe

theorem TnodeLayout.peConstTy {tags : TypeEnv} (L : TnodeLayout tags) :
    fieldLayout? tags (.const_ tnodeTy) "pe" = some (0, pqEntryTy) := by
  simpa [fieldLayout?, CTy.unqual, tnodeTy] using L.hPe

theorem TnodeLayout.cycleTy {tags : TypeEnv} (L : TnodeLayout tags) :
    fieldLayout? tags tnodeTy "cycle" = some (16, u64TTy) := by
  simpa [fieldLayout?, CTy.unqual, tnodeTy] using L.hCycle

theorem TnodeLayout.priTy_fl {tags : TypeEnv} (L : TnodeLayout tags) :
    fieldLayout? tags tnodeTy "pri" = some (24, priTTy) := by
  simpa [fieldLayout?, CTy.unqual, tnodeTy] using L.hPri

theorem TnodeLayout.incTy {tags : TypeEnv} (L : TnodeLayout tags) :
    fieldLayout? tags priTTy "inc" = some (4, u8TTy) := by
  simpa [fieldLayout?, CTy.unqual, priTTy] using L.hInc

theorem TnodeLayout.indexConstTy {tags : TypeEnv} (L : TnodeLayout tags) :
    fieldLayout? tags (.const_ pqEntryTy) "index" = some (0, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, pqEntryTy] using L.pqL.hIndex

/-! ## 2. `nghttp3_tnode_free` -/

def tnodeFreeSpec : PCMFnSpec where
  paramTys := [.ptr tnodeTy]
  retTy := .void
  ghost := Val
  pre := fun p args => ⌜args = [p] ∧ (p = .null ∨ ∃ b o, p = .ptr b o)⌝
  post := fun _ _ rv => ⌜rv = .void⌝

theorem tnode_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_tnode_free"
      tnodeTU_fn_nghttp3_tnode_free tnodeFreeSpec := by
  pcm_enter
  obtain ⟨⟨hargs, hp⟩, hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  rcases hp with rfl | ⟨b, o, rfl⟩ <;> pcm_steps

/-! ## 3. `nghttp3_tnode_is_scheduled` -/

def tnodeIsScheduledSpec (tags : TypeEnv) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ tnodeTy)]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (tb, to_, idx) := g
    ⌜args = [.ptr tb (Int64.ofInt (to_ : Int))] ∧ to_ + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags tb to_ q sizeTy (.int .u64 idx)
  post := fun g _ rv =>
    let (tb, to_, idx) := g
    ⌜rv = .int .i32 (if idx ≠ pqBadIndex then 1#32 else 0#32)⌝ ∗
    PointsTo tags tb to_ q sizeTy (.int .u64 idx)

private theorem castVal_i32_self (m : Mem) (v : BitVec 32) :
    castVal m (.int .i32) (.int .i32 v) = some (.int .i32 v) := by
  unfold castVal CTy.isVoid CTy.intKind? CTy.unqual ofIntCast
  simp only [Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]

theorem tnode_is_scheduled_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : TnodeLayout prog.tags) (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_tnode_is_scheduled"
      tnodeTU_fn_nghttp3_tnode_is_scheduled (tnodeIsScheduledSpec prog.tags q) := by
  pcm_enter
  rcases _g with ⟨tb, to_, idx⟩
  dsimp only [tnodeIsScheduledSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflPe := L.peConstTy
  have hflIdx : fieldLayout? prog.tags pqEntryTy "index" = some (0, sizeTy) := by
    simpa [fieldLayout?, CTy.unqual, pqEntryTy] using L.pqL.hIndex
  have hlim0 : to_ + 0 < ptrDiffLimit := by omega
  have h0 : to_ + 0 = to_ := Nat.add_zero to_
  have _hSt : PCMSt _m
      ((StackSlot prog.tags _b (.ptr (.const_ tnodeTy)) (.ptr tb (Int64.ofInt (to_ : Int))) ∗ pemp) ∗
       PointsTo prog.tags tb (to_ + 0 + 0) q sizeTy (.int .u64 idx)) _F := by
    simpa [h0] using _hSt
  iterate 7 pcm_step
  have hread : Sem.readVal prog.tags _m tb (Int64.ofInt ((to_ + 0 + 0 : Nat) : Int)) sizeTy = some (.int .u64 idx) :=
    PCMSt.readVal (_hSt.conseq (show _ ⊢
      PointsTo prog.tags tb (to_ + 0 + 0) q sizeTy (.int .u64 idx) ∗
      StackSlot prog.tags _b (.ptr (.const_ tnodeTy)) (.ptr tb (Int64.ofInt (to_ : Int))) by pcm_cancel))
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hflIdx, bind, Option.bind, pure, Pure.pure]
    have hto := SepLogic.PCM.ContractBridge.int64_ofNat_toInt hlim0
    rw [hto, show ((to_ + 0 : Nat) : Int) + (0 : Nat) = ((to_ + 0 + 0 : Nat) : Int) by push_cast; rfl]
    simp only [hread, sizeTy, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, Option.map]; rfl) ?_
  iterate 4 pcm_step
  refine WP.return_val_pcm rfl rfl (castVal_i32_self _ _) rfl (by pcm_free_stack) (fun _hPost => ?_)
  refine hk _ _ _ ?_ trivial
  refine _hPost.conseq (psep_pure_intro_left ?_ (by simpa [h0] using Entails.refl _))
  change Val.int .i32 (if cmpOrd .ne
      ((BitVec.ofInt 64 (idx.toNat : Int)).toNat : Int)
      ((BitVec.ofInt 64 ((BitVec.ofInt 64 18446744073709551615).toNat : Int)).toNat : Int) = true
      then 1#32 else 0#32) = _
  have hidxM : (BitVec.ofInt 64 (idx.toNat : Int)).toNat = idx.toNat := by simp
  have hbadM : (BitVec.ofInt 64 ((BitVec.ofInt 64 18446744073709551615).toNat : Int)).toNat = 18446744073709551615 := by decide
  have hbn : pqBadIndex.toNat = 18446744073709551615 := by decide
  rw [hidxM, hbadM]
  by_cases hne : idx ≠ pqBadIndex
  · have hnat : (idx.toNat : Int) ≠ 18446744073709551615 := fun heq => hne (BitVec.eq_of_toNat_eq (by omega))
    simp [hne, cmpOrd, hnat]
  · have heq : idx = pqBadIndex := Classical.not_not.mp hne
    subst heq
    simp [pqBadIndex, cmpOrd]

end Nghttp3.Proof.Tnode
