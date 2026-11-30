import Zlib.Proof.Gzread.Api.GetcW2

/-! # `gzgetc`: the semantic steps of the fast path and the return with the slot `buf` freed
(`Zlib.Proof.GzreadApiGetcW3`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

theorem gzra_u32_dec (xh : Nat) (h1 : 1 ≤ xh) (h2 : xh < 2 ^ 32) :
    BitVec.ofNat 32 xh + BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt = BitVec.ofNat 32 (xh - 1) := by
  apply BitVec.eq_of_toNat_eq
  have e1 : (BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat = 2 ^ 32 - 1 := rfl
  rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem gzra_i64_inc_inRange {x : Int} (h1 : -(2 ^ 63) ≤ x) (h2 : x + 1 ≤ 2 ^ 63 - 1) :
    IntKind.i64.inRange (x + 1) = true := by
  have e1 : IntKind.i64.minVal = -(2 ^ 63) := by decide
  have e2 : IntKind.i64.maxVal = 2 ^ 63 - 1 := by decide
  unfold IntKind.inRange
  rw [e1, e2]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem gzra_i64_toInt_inc {P : BitVec 64} (h2 : P.toInt + 1 ≤ 2 ^ 63 - 1) :
    (P + BitVec.ofInt 64 1).toInt = P.toInt + 1 := by
  rw [BitVec.toInt_add, BitVec.toInt_ofInt]
  have e2 : ((1 : Int)).bmod (2 ^ 64) = 1 := by decide
  rw [e2]
  have h1 : -(2 ^ 63 : Int) ≤ P.toInt := BitVec.le_toInt P
  have hm : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [hm]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The fast-path stores `x.have--; x.pos++; x.next++` as one coherent read step (needs `skip = 0`). -/
theorem gzra_getc_fastStep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m1 mC : Mem} {os : OSState} {gw : GzWitness} {x : Int} {hv : Nat}
    (hst : GzReadStepPre prog gEnv m0 os0 m1 os gw) (hinvT : GzStateInv prog.tags gEnv m1 gw)
    (hmut : MemMutRange m1 mC gw.gzBid 0 24)
    (hx : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x)
    (hhv : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some hv)
    (hsk : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0)
    (hpos' : readIntField? prog.tags mC (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (x + 1))
    (hhv' : readNatField? prog.tags mC (.ptr gw.gzBid 0) "gzFile_s" "have" = some (hv - 1))
    (hnext' : ∀ ob xOff, readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) →
      readField? prog.tags mC (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat (xOff + 1))))
    (hv0 : hv ≠ 0) (hb1 : x + 1 ≤ 2 ^ 63 - 1) :
    FrozenGzReadStepPost prog gEnv m0 os0 m1 os gw (fun _ => False) mC os gw ∧ GzStateInv prog.tags gEnv mC gw ∧
      readIntField? prog.tags mC (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by
  obtain ⟨gblk, hgb, _⟩ := hst.2.1.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
  have hgS : (m1.blocks gw.gzBid).isSome = true := by rw [hgb]; rfl
  have heff : OSLocalEffect m1 mC os os (gzrdCopyMr gw.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr m1 os _) hmut hgS (.head _) (Nat.le_refl _) (Nat.le_refl _)
  have hpos1 : readIntField? prog.tags mC (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (x + ((1 : Nat) : Int)) := by
    simpa using hpos'
  obtain ⟨B, hmodeC, hskC⟩ := gzrd_copyWrite_base (tP := false) (k := 1) h hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 heff
    hx hhv hsk hpos1 hhv' hnext' (by omega) hv0 (by omega)
  obtain ⟨T, _, _⟩ := gzrd_copyWrite_base (tP := true) (k := 1) h hst.1 hinvT hst.2.2.1 hst.2.2.2.1 heff
    hx hhv hsk hpos1 hhv' hnext' (by omega) hv0 (by omega)
  have hne : gw.gzBid ≠ os.errnoBlk := by
    rw [hst.1.2.2.errnoBlkEq]; exact (hst.2.2.2.1 gw.gzBid (by simp [GzWitness.ownedList])).2
  have hsafe := gzStrmMsgSafe_of_osLocalEffect h heff hgb hne id rfl
    (fun r hr _ => by rcases gzrdCopyMr_mem hr with rfl; dsimp only; omega) hst.2.2.2.2.2
  exact ⟨frozenGzReadStepPost_of_gzOnly hst heff (fun r hr => by rcases gzrdCopyMr_mem hr with rfl; rfl) B hmodeC hsafe,
    T, hskC⟩

/-- The function post of `gzgetc` after read steps from the slot memory, with the slot `buf` freed. -/
theorem gzra_getc_retStep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mA mR : Mem} {os osR : OSState} {gw gwR : GzWitness} {bid : BlockId}
    (hslot : StackSlotExt [bid] m mA) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 mA os gw (fun b => b = bid) mR osR gwR)
    (hinvR : GzStateInv prog.tags gEnv mR gwR) (hRR : GzReadRest prog.tags mR gw.gzBid)
    (hstk : ∃ b0, mR.blocks bid = some b0 ∧ b0.kind = .stack)
    (hb1 : ∀ rb, os.readBudget = some rb → ∃ rb', osR.readBudget = some rb' ∧ rb' ≤ rb)
    (hb2 : os.readBudget.isSome = true → osR.readBudget.isSome = true) (r : BitVec 32) :
    GzraPostR gzraRetI32 prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) (mR.freeStack [bid]) osR := by
  obtain ⟨sblk, hsb, hsk⟩ := hstk
  have hstk' : ∀ x ∈ [bid], ∃ b0, mR.blocks x = some b0 ∧ b0.kind = .stack := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact ⟨sblk, hsb, hsk⟩
  rw [gzAv_freeStack_single hsb hsk]
  have FT := gzrd_frozenStep_mono (Y := fun b => (fun _ => False) b ∨ b = bid) (fun _ h => Or.inr h) F
  have FD := gzrd_frozenStep_dropX (gzrd_frozenStep_dropW hslot hstk' hlib FT)
    (hslot.abs_clean bid (List.mem_singleton.mpr rfl)) (dropBlks_blocks_mem _ _ (List.mem_singleton.mpr rfl))
  obtain ⟨gblk, hgb, _⟩ := hgw.2.1
  have hnb : gw.gzBid ∉ [bid] := hslot.not_mem_of_some hgb
  refine ⟨⟨⟨r, rfl⟩, hb1, hb2, Or.inr ⟨gw.gzBid, rfl, hmode, fun gwX hgX hiX _ => ?_⟩⟩, fun gb hg _ => ?_⟩
  · have e := GzStateInvBase.gzr_witness_unique hgw hiX hgX.symm hmode
    subst e
    exact ⟨gwR, FD, gzrd_drop_gzStateInvBase hstk' hinvR⟩
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq, and_true] at hg
    subst hg
    exact hRR.congr_block (dropBlks_blocks_not_mem _ _ hnb)

def gzraGetcSlow : List AnnStmt := gzraGetcRest.drop 1

/-- Named continuation: `return gz_read(state, buf, 1) < 1 ? -1 : buf[0];` from a reached state. -/
def GzraGetcSlowHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (k : ContPost) (bid : BlockId) (hle : m.nextBlock ≤ bid)
    (base : UInt64) (hba : base.toNat % max 1 (alignofTy prog.tags gzraBufTy) = 0) (m1 : Mem) (gw1 : GzWitness),
    GzraPreR prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 (gzraGetcSlot prog.tags m bid hle base hba) os gw m1 os gw1 →
    (∀ b ∈ gw1.ownedList, b ∈ gw.ownedList) →
    GzReadRest prog.tags m1 gw.gzBid →
    (strict = true → os.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzgetc (GzraPostR gzraRetI32 prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzraDirRegs gw.gzBid, stack := gzraGetcStk bid, mem := m1, os := os } gzraGetcSlow

end Zlib.Proof.GzreadApi
