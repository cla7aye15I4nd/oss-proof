import Zlib.Proof.Gzread.Avail.LoadPre

/-! # `gz_avail`, segment 3: `if (state->eof == 0)` and the final `return 0` (`Zlib.Proof.GzreadAvailVC4`)

The refill block is left as `GzAvailBlockVC`: it must end (normally) in a state from which
`return 0` satisfies `FrozenGzAvailPost`, or return `-1` itself. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `then` branch of `if (state->eof == 0)`. -/
def gzAvailRefillBlock (strict : Bool) : AnnStmt :=
  match (gzAvailBodyList strict).drop 3 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

/-- Normal exit of the refill block: registers and the `got` slot unchanged, and `return 0`
from the resulting state satisfies the frozen post. -/
def gzAvailJ (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz bid : BlockId) :
    SymState → Prop := fun s' =>
  s'.regs = [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
      ("state", .ptr gz 0, gzAvailStateTy)] ∧
    s'.stack = [("got", bid, .int .u32)] ∧
    FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 0)) (s'.mem.freeStack [bid]) s'.os

/-- Remaining VC of `gz_avail`: the refill block. -/
def GzAvailBlockVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
    (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0)
    (hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags (.int .u32))),
    (∀ e, readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some e → e = 0 ∨ e = -5) →
    readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some 0 →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      { gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_avail (FrozenGzAvailPostE prog gEnv m0 os0) m os [.ptr gz 0]) 1 with
        normal := gzAvailJ prog gEnv m0 os0 m os gz bid }
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
          ("state", .ptr gz 0, gzAvailStateTy)],
        stack := [("got", bid, .int .u32)],
        mem := allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
          .rw .stack base (fun _ => .undef) hsz hal hba,
        os := os }
      (gzAvailRefillBlock strict)

theorem gzAvail_refill {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {m : Mem} {os : OSState} {gz : BlockId}
    (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0])
    (HB : GzAvailBlockVC prog strict contracts gEnv m0 os0 m os gz) :
    GzAvailRefillVC prog strict contracts gEnv
      (fnEntryPost gzreadTU_fn_gz_avail (FrozenGzAvailPostE prog gEnv m0 os0) m os [.ptr gz 0]) m os gz := by
  intro bid hle base hba hsz hal herr heof
  obtain ⟨gw, _, hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  subst hargs
  rcases hstep.2.1 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _⟩
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := hgz_blk
  have hgzne : gw.gzBid ≠ bid := fun he => by rw [he, m.fresh bid hle] at hgzb; cases hgzb
  have hagz := allocAt_blocks_ne m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba hgzne
  have hok_g := gzStateLayoutOK_of_init h
  have heof' : readIntField? prog.tags (allocAt m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba)
      (.ptr gw.gzBid 0) "gz_state" "eof" = some 0 := by rw [readIntField?_congr_block prog.tags hagz]; exact heof
  obtain ⟨_, _, hfrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl heof'
  have hsat := (gzState_to_structAt_empty h ⟨gzb, hagz.trans hgzb, hgzk, hgzp, hgzs, hgza⟩
      (by rw [readField?_congr_block prog.tags hagz]; exact hpath_f)).withField
      (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) hfrv
  dsimp only [gzAvailBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzAvailCfg, gzreadTU_fn_gz_avail]
  simp only [List.drop]
  refine vcStmtListGen_split1 (gzAvailJ prog gEnv m0 os0 m os gw.gzBid bid) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · rw [vcStmtGen_ifStmt_none_mk]
    unfold vcExprR; gz_read h, hsat, "eof"; unfold vcExprR; refine vcBinary_i32_eq ?_
    refine vcBranch_int_ne_zero (by decide) ?_
    exact HB bid hle base hba hsz hal herr heof
  · rintro ⟨r', stk', mem', os'⟩ ⟨hr, hs, hpost⟩
    dsimp only at hr hs hpost
    subst hr hs
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_i32 ?_
    dsimp only [SymState.exitFn, List.map]
    exact hpost

end Zlib.Proof
