import Zlib.Proof.Deflate.Main.Init.Hdr

/-!
# `deflate()` segment 3b body, part 2 (`Zlib.Proof.DeflateMainInitPsm`): `putShortMSB(s, header)`
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- Named hypothesis (pure): `PutShortMSBPre2` for the header word at the INIT_STATE entry memory. -/
def DMPsmPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf →
    (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    ∀ m5, DM6St prog m4 m5 st → DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw →
    readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" = some 42 →
    ∀ (hv : BitVec IntKind.u32.bits),
    PutShortMSBPre2 prog gEnv m0 os0 m5 os [.ptr st 0, .int .u32 hv] ∧
    readNatField? prog.tags m5 (.ptr st 0) "internal_state" "pending" = some 0

/-- Named hypothesis: the INIT_STATE block after the first `putShortMSB`. -/
def DMInitRest2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf →
    (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    ∀ m5, DM6St prog m4 m5 st → DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw →
    readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" = some 42 →
    ∀ (hv lfv : BitVec IntKind.u32.bits),
    ∀ m6, FrozenPutShortMSBPost prog gEnv m0 os0 m5 os [.ptr st 0, .int .u32 hv] .void m6 os →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmBlkK (kJoinOf (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) (fun s' => ∃ m6, DMGzPre prog gEnv m0 os0 m3 m6 os sb soff flush dw lf ∧ DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw ∧ s' = { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os })))
      { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os } (dmInitStmts.drop 7)

theorem dmInitRest_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hpp : DMPsmPre prog gEnv m0 os0)
    (hr2 : DMInitRest2 h userExt B) : DMInitRest h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
    m5 h6 hinv5 hs42 hv lfv
  have hpp' := hpp m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    m4 h4 hfc m5 h6 hinv5 hs42 hv
  have hr2' := hr2 m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    m4 h4 hfc m5 h6 hinv5 hs42 hv lfv
  let ps := putShortMSBSpec h userExt
  have hsplit : dmInitStmts.drop 6 = (match dmInitStmts.drop 6 with | s :: _ => s | [] => .block []) ::
      dmInitStmts.drop 7 := by rfl
  rw [hsplit, show ∀ (x : AnnStmt) (l : List AnnStmt), x :: l = [x] ++ l from fun _ _ => rfl]
  refine vcStmtListGen_append (J := fun s' => ∃ m6,
      FrozenPutShortMSBPost prog gEnv m0 os0 m5 os [.ptr st 0, .int .u32 hv] .void m6 os ∧
      s' = { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨m6, hpo, rfl⟩; exact hr2' m6 hpo
  dsimp only [dmInitStmts, dmInitThen, dmInitIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  vc_steps
  rw [h.base.gEnv_lookup_none "putShortMSB" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "putShortMSB" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_putShortMSB]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "putShortMSB" with
    | none => False | some spec => _
  rw [dm_ctr_psm h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨ps.sym_eq, ps.retTy_eq.symm, by rw [ps.paramTys_eq]; rfl, ps.variadic_eq.symm, ?_⟩
  have hco : coerceCallArgs m5 ps.spec.paramTys ps.spec.variadic
      [(.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (.int .u32 hv, CTy.int IntKind.u32)] = some [.ptr st 0, .int .u32 hv] := by
    rw [ps.paramTys_eq, ps.variadic_eq]
    simp [deflateTU_fn_putShortMSB, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid,
      Sem.ofIntCast, IntKind.signed, guard]
    try (congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv.isLt)
  rw [hco]; dsimp only; rw [ps.pre_eq]
  refine ⟨hpp'.1, fun rv m6 os6 hpo => ?_⟩
  rw [ps.post_eq] at hpo
  have hpo0 := hpo
  obtain ⟨⟨hrv, hos6, _⟩, _⟩ := hpo
  subst hrv; subst hos6
  vc_steps
  first | exact ⟨m6, hpo0, rfl⟩ | exact ⟨m6, hpo0, by simp [SymState.exitBlock, freeStack_nil, dmRegs3]⟩

end Zlib.Proof
