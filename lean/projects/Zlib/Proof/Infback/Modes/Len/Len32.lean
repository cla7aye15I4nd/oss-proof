import Zlib.Proof.Infback.Modes.Len.Len31

/-!
# `Zlib.Proof.InfbackModesLen32` — `LOAD();` as one block
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem vc_load {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {m : Mem} {os : OSState} {k : ContPost} {sblk stblk nblk : Block}
    {ob : BlockId} {oo : Int64} {nx : Val} {lft hv hd bt : Nat}
    (hsb : m.blocks ctx.sb = some sblk) (hstb : m.blocks ctx.ibw.stBid = some stblk)
    (hnb : m.blocks ctx.nextBid = some nblk) (hnsz : nblk.size = 8) (hnperm : nblk.perm = .rw)
    (hnba : nblk.baseAddr.toNat % 8 = 0)
    (r_no : Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff 24) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr ob oo))
    (r_ao : Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff 32) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 lft)))
    (r_ni : Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff 0) (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) =
      some nx)
    (hnx : nx = .null ∨ ∃ b o, nx = .ptr b o)
    (r_ai : Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff 8) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 hv)))
    (r_h : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 96 (.int .u64) = some (.int .u64 (BitVec.ofNat 64 hd)))
    (r_b : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 104 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 bt)))
    (hk : ∀ m', MemMutRange m m' ctx.nextBid 0 8 →
      Sem.readVal ctx.prog.tags m' ctx.nextBid 0 u8ConstPtrTy = some nx →
      k.normal { regs := mkIbRegs ctx { rv with put := .ptr ob oo, left := lft, have_ := hv, hold := hd, bits := bt }, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os } ibLoadA := by
  unfold ibLoadA
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  refine ib_seq1 (fun s' => s' = { regs := mkIbRegs ctx { rv with put := .ptr ob oo }, stack := ctx.stkEnv, mem := m, os := os })
    (fun _ => rfl) (fun _ => rfl) (vc_load_put hsb r_no rfl) ?_
  rintro s1 rfl
  refine ib_seq1 (fun s' => s' = { regs := mkIbRegs ctx { rv with put := .ptr ob oo, left := lft }, stack := ctx.stkEnv, mem := m, os := os })
    (fun _ => rfl) (fun _ => rfl) (vc_load_left hsb r_ao rfl) ?_
  rintro s2 rfl
  refine ib_seq1 (fun s' => ∃ m', s' = { regs := mkIbRegs ctx { rv with put := .ptr ob oo, left := lft }, stack := ctx.stkEnv, mem := m', os := os } ∧
      MemMutRange m m' ctx.nextBid 0 8 ∧ Sem.readVal ctx.prog.tags m' ctx.nextBid 0 u8ConstPtrTy = some nx)
    (fun _ => rfl) (fun _ => rfl) (vc_load_next hsb r_ni hnx hnb hnsz hnperm hnba (fun m' h1 h2 => ⟨m', rfl, h1, h2⟩)) ?_
  rintro s3 ⟨m', rfl, hmut, hrdn⟩
  have hne_sb : ctx.sb ≠ ctx.nextBid := (IbFrame.sb_ne_stk ctx).1
  have hne_st : ctx.ibw.stBid ≠ ctx.nextBid := (IbFrame.st_ne_stk ctx).1
  have hsb' : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ hne_sb
  have hst' : m'.blocks ctx.ibw.stBid = m.blocks ctx.ibw.stBid := hmut.2.1 _ hne_st
  refine ib_seq1 (fun s' => s' = { regs := mkIbRegs ctx { rv with put := .ptr ob oo, left := lft, have_ := hv }, stack := ctx.stkEnv, mem := m', os := os })
    (fun _ => rfl) (fun _ => rfl)
    (vc_load_have (hsb'.trans hsb) ((readVal_eq_of_blocks_eq _ hsb' _ _).trans r_ai) rfl) ?_
  rintro s4 rfl
  refine ib_seq1 (fun s' => s' = { regs := mkIbRegs ctx { rv with put := .ptr ob oo, left := lft, have_ := hv, hold := hd }, stack := ctx.stkEnv, mem := m', os := os })
    (fun _ => rfl) (fun _ => rfl)
    (vc_load_hold (hst'.trans hstb) ((readVal_eq_of_blocks_eq _ hst' _ _).trans r_h) rfl) ?_
  rintro s5 rfl
  rw [vcStmtListGen_singleton_mk]
  exact vc_load_bits (hst'.trans hstb) ((readVal_eq_of_blocks_eq _ hst' _ _).trans r_b)
    ⟨rfl, rfl, hk m' hmut hrdn⟩

end Zlib.Proof.Infback
