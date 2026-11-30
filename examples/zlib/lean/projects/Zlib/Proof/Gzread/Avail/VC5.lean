import Zlib.Proof.Gzread.Avail.Closed

/-! # `gz_avail`, segment 4: entering the refill block (`Zlib.Proof.GzreadAvailVC5`)

`GzAvailBlockVC` splits, for any intermediate predicate `Jc`, into the
"copy what's there to the start" statement (`if (strm->avail_in) { ... }`) and the rest
(`gz_load` call, `strm->avail_in += got; strm->next_in = state->in;`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Continuation inside the refill block (2 registers, 1 stack slot at entry). -/
def gzAvailBlockK (k : ContPost) : ContPost :=
  { normal := fun s' => k.normal (s'.exitBlock 2 1)
    onBreak := fun s' => k.onBreak (s'.exitBlock 2 1)
    onContinue := fun s' => k.onContinue (s'.exitBlock 2 1)
    onReturn := k.onReturn
    onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock 2 1) }

/-- The statements of the refill block. -/
def gzAvailInnerList (strict : Bool) : List AnnStmt :=
  match gzAvailRefillBlock strict with
  | .block l => l
  | _ => []

/-- Continuation at the end of the refill block, as in `GzAvailBlockVC`. -/
abbrev gzAvailK0 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz bid : BlockId) :
    ContPost :=
  { gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_avail (FrozenGzAvailPostE prog gEnv m0 os0) m os [.ptr gz 0]) 1 with
    normal := gzAvailJ prog gEnv m0 os0 m os gz bid }

theorem gzAvail_block {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv} {m : Mem} {os : OSState} {gz : BlockId}
    (Jc : BlockId → SymState → Prop)
    (HA : ∀ (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
      (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0)
      (hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags (.int .u32))),
      (∀ e, readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some e → e = 0 ∨ e = -5) →
      readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some 0 →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { gzAvailBlockK (gzAvailK0 prog gEnv m0 os0 m os gz bid) with normal := Jc bid }
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
            ("state", .ptr gz 0, gzAvailStateTy)],
          stack := [("got", bid, .int .u32)],
          mem := allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
            .rw .stack base (fun _ => .undef) hsz hal hba,
          os := os }
        ((gzAvailInnerList strict).headD .nop))
    (HB : ∀ (bid : BlockId), m.nextBlock ≤ bid →
      (∀ e, readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some e → e = 0 ∨ e = -5) →
      readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some 0 →
      ∀ s', Jc bid s' →
        vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
          (gzAvailBlockK (gzAvailK0 prog gEnv m0 os0 m os gz bid)) s' ((gzAvailInnerList strict).drop 1)) :
    GzAvailBlockVC prog strict contracts gEnv m0 os0 m os gz := by
  intro bid hle base hba hsz hal herr heof
  dsimp only [gzAvailRefillBlock, gzAvailBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzAvailCfg,
    gzreadTU_fn_gz_avail]
  simp only [List.drop]
  rw [vcStmtGen_block_cons_mk]
  exact vcStmtListGen_split1 (Jc bid) (fun _ => rfl) (fun _ => rfl) (HA bid hle base hba hsz hal herr heof)
    (HB bid hle herr heof)

end Zlib.Proof
