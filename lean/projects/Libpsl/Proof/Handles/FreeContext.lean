import Libpsl.Proof.Handles.FreeStatic
import Libpsl.Proof.ApiHistory
import Libpsl.Proof.Psl.ApiView
import C99.Proof.InitContents

/-! Public-contract cases for releasing null and built-in contexts. -/

namespace Libpsl.Proof.Handles

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Psl Libpsl.Spec Libpsl.Contract

def freeContextPre (tags : TypeEnv) (view : ApiView) : Mem → List Val → Prop :=
  fun m args => psl_free_contract.pre tags (fun _ => False) view m args

def freeContextPost (tags : TypeEnv) (view : ApiView) :
    Mem → List Val → Val → Mem → Prop :=
  fun m args rv m' => psl_free_contract.post tags (fun _ => False) view m args rv m' view

private theorem allocVarInit_noInit_zeroBytes {prog : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' : Nat} {d : VarDecl}
    {bid : BlockId} {ty : CTy} (hno : d.init? = none)
    (hinit : allocVarInit prog env m base strBase idx ns d = some (bid, ty, m', ns')) :
    ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .global ∧
      (blk.perm = .ro ↔ (resolveDeclTy d.ty none).isReadOnly = true) ∧
      ∀ i, blk.bytes i = .byte 0 := by
  have hbody := hinit
  unfold allocVarInit at hbody
  simp only [hno, bind, Option.bind, pure, Pure.pure] at hbody
  cases ha : allocChecked m (max 1 (sizeofTy prog.tags (resolveDeclTy d.ty none)))
      (max 1 (alignofTy prog.tags (resolveDeclTy d.ty none))) .rw .global (base idx)
      (fun _ => .byte 0) with
  | none => simp [ha] at hbody
  | some pair =>
      rcases pair with ⟨bid0, m1⟩
      simp only [ha, Option.some.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨blk, hb, hsize, halign, hbytes⟩ :=
        C99.Proof.allocChecked_new_block_contents ha
      rcases hbytes with ⟨hperm, hkind, hbase, hzero⟩
      let outBlk : Block := if (resolveDeclTy d.ty none).isReadOnly then
        { blk with perm := .ro } else blk
      refine ⟨outBlk, ?_, ?_, ?_, ?_⟩
      · by_cases hro : (resolveDeclTy d.ty none).isReadOnly = true <;>
          simp [outBlk, hb, hro]
      · by_cases hro : (resolveDeclTy d.ty none).isReadOnly = true <;>
          simp [outBlk, hkind, hro]
      · by_cases hro : (resolveDeclTy d.ty none).isReadOnly = true <;>
          simp [outBlk, hro, hperm]
      · intro i
        by_cases hro : (resolveDeclTy d.ty none).isReadOnly = true <;>
          simp [outBlk, hro, hzero i]

end Libpsl.Proof.Handles
