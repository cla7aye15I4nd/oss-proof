import Zlib.Proof.Gzread.Load.VC8

/-! # `gz_load`: `GzLoadRestVC` from the post-loop VC (`Zlib.Proof.GzreadLoadVC9`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- VC of the statements after the loop (`if (ret < 0) {...}`, `if (ret == 0) ...`, `return 0`),
for the loop-exit states. -/
def GzLoadPostLoopVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId)
    (hoff : Int64) (m1 m2 m3 : Mem) (fdv : BitVec 32),
    GzLoadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff] →
    bo + len.toNat < 2 ^ 63 →
    (strict = true → os.readBudget.isSome = true) →
    Sem.writeVal m gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) (.int .i32 0) = some m1 →
    Sem.writeVal m1 os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m2 →
    Sem.writeVal m2 hb hoff (.int .u32) (.int .u32 0) = some m3 →
    Sem.readVal prog.tags m3 gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))) (.int .i32) =
      some (.int .i32 fdv) →
    let kTop := gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_load (FrozenGzLoadPostCoh prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]) 4
    let L := (gzLoadBodyList (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags)).drop 6
    (∀ mc osc hv gv v m' os', GzLoadLoopRel strict bb bo len hb hoff m3 os mc osc hv →
      Sem.readVal prog.tags mc hb hoff (.int .u32) = some (.int .u32 hv) → hv.toNat ≤ len.toNat →
      gv.toNat = min (len - hv).toNat (2 ^ 30) →
      ReadPost mc osc [.int .i32 fdv, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))]
        (.int .i64 v) m' os' →
      (BitVec.ofInt 32 v.toInt).toInt ≤ 0 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) kTop
        (SymState.mk (gzLoadRegsL gw.gzBid (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv)
          (.int .i32 (BitVec.ofInt 32 v.toInt))) [] m' os') L) ∧
    (∀ mc osc hv (gv : BitVec 32) (rv : BitVec 32), GzLoadLoopRel strict bb bo len hb hoff m3 os mc osc hv →
      Sem.readVal prog.tags mc hb hoff (.int .u32) = some (.int .u32 hv) → hv = len → 0 < hv.toNat → 0 < rv.toInt →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) kTop
        (SymState.mk (gzLoadRegsL gw.gzBid (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv) (.int .i32 rv)) [] mc osc) L)

theorem gzLoadRestVC_of_postLoop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {strict : Bool} {contracts : ContractEnv} {c : CallContract}
    (hc : contracts "read" = some c) (hsym : c.sym = "read") (hret : c.retTy = .int .i64)
    (hpt : c.paramTys = [.int .i32, .ptr .void, .int .u64]) (hva : c.variadic = false)
    (hcpre : ∀ m os args, ReadPre m os args → (strict = true → os.readBudget.isSome = true) → c.pre m os args)
    (hpost : c.post = ReadPost)
    (HP : GzLoadPostLoopVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict contracts) :
    GzLoadRestVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict contracts
      (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags) := by
  intro m os gw bufPtr len hb hoff m1 m2 m3 hpre hstr hw1 hw2 hw3
  have hpre0 := hpre
  obtain ⟨gw', bufPtr', len', havePtr, hb', hoff', hargs, hstep, hhp, hcell, hhpath, hhmsg, hhe, hhs, hhstrm, hhin,
    hhout, hgzhb, hwr, hdisj, _, hdisj2, _, _, _⟩ := hpre
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hgzeq, rfl, hleq, hhpeq⟩ := hargs
  have hlen : len' = len := by cases hleq; rfl
  subst hlen hhp
  simp only [Val.ptr.injEq] at hhpeq
  obtain ⟨rfl, rfl⟩ := hhpeq
  obtain ⟨bb, boff, bblk, rfl, hbbm, hbbrw, hbbin⟩ := hwr
  have hb0 : 0 ≤ boff.toInt := by simp [Mem.inBounds] at hbbin; omega
  have hboff := int64_eq_ofNat_toNat hb0
  generalize hbo_def : boff.toInt.toNat = bo at hboff
  subst hboff
  have hbo_in : bo + len'.toNat ≤ bblk.size := by
    simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hbbin
    have := int64_ofNat_toInt_toNat (n := bo) (by have := bblk.sizeLt; have h63 : ptrDiffLimit = 2 ^ 63 := rfl; omega)
    rw [this] at hbbin; exact hbbin.2
  have hbo : bo + len'.toNat < 2 ^ 63 := by
    have := bblk.sizeLt; have h63 : ptrDiffLimit = 2 ^ 63 := rfl; omega
  obtain ⟨hlib, hinv, _, hfresh, hstrv, _⟩ := hstep
  have hgz_mem : gw'.gzBid ∈ gw'.ownedList := by simp [GzWitness.ownedList]
  obtain ⟨_, ⟨gblk, hgb, _⟩, _, _, _, fd, _, _, _, _, _, _, _, _, _, _, _, _, f2, _⟩ := hinv
  rw [← hgzeq] at hgb hgzhb hdisj
  have herrEq := hlib.2.2.errnoBlkEq
  have hge : gw.gzBid ≠ os.errnoBlk := by rw [hgzeq, herrEq]; exact (hfresh _ hgz_mem).2
  have hgzs : os.strerrorBlk ≠ some gw.gzBid := fun hs => (hstrv _ (hgzeq ▸ hs)).1 hgz_mem
  have hbbe : bb ≠ os.errnoBlk := fun he => hdisj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
  have hbbs : os.strerrorBlk ≠ some bb := fun hs => hdisj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs)))))
  have hgzbb : gw.gzBid ≠ bb := fun he => hdisj bb rfl (Or.inl he.symm)
  have hhbs : os.strerrorBlk ≠ some hb := fun hs => hhs hb hs rfl
  have hhbb : hb ≠ bb := fun he => hdisj2 bb rfl he.symm
  have herrs : os.strerrorBlk ≠ some os.errnoBlk := fun hs => (hstrv _ hs).2.2.1 rfl
  rw [herrEq] at hge hbbe hhe herrs
  -- facts at `m3`
  obtain ⟨gblk3, hgz3, _⟩ := blocks_meta_of_writeVal3 hw1 hw2 hw3 hgb
  obtain ⟨bblk3, hbb3, hbbm3⟩ := blocks_meta_of_writeVal3 hw1 hw2 hw3 hbbm
  obtain ⟨eblk, heb, hes, hea, hep, hek⟩ := hlib.2.2.errnoValid
  rw [herrEq] at heb
  obtain ⟨eblk3, heb3, hebm3⟩ := blocks_meta_of_writeVal3 hw1 hw2 hw3 heb
  have hcell3 := TypedCell.of_writeVal hw3 (TypedCell.of_writeVal hw2 (TypedCell.of_writeVal hw1 hcell))
  obtain ⟨hb2', hoff2', hblk2, hp2, hhb2, _⟩ := TypedCell.of_writeVal hw2 (TypedCell.of_writeVal hw1 hcell)
  cases hp2
  have hrd3 := readVal_writeVal_same_int prog.tags hhb2 hw3
  have hfd0 := (readVal_i32_of_readIntField?_schema (gzStateLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "fd" = some _) rfl f2).2.2
  rw [← hgzeq] at hfd0
  have hfd3 : Sem.readVal prog.tags m3 gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))) (.int .i32) =
      some (.int .i32 (BitVec.ofInt 32 fd)) := by
    obtain ⟨gblk1, hgb1, _⟩ := blocks_meta_of_writeVal hw1 hgb
    obtain ⟨gblk2, hgb2, _⟩ := blocks_meta_of_writeVal hw2 hgb1
    have e1 := readVal_eq_of_memMutRange (tags := prog.tags) (os := os0) (memMutRange_of_writeVal_int hgb hw1) hgb hge (by decide)
      (off := Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))) (ty := .int .i32) (Or.inr (by rw [sizeofTy_int]; decide))
    have e2 : Sem.readVal prog.tags m2 gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))) (.int .i32) =
        Sem.readVal prog.tags m1 gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))) (.int .i32) :=
      readVal_congr_block_gz prog.tags (writeVal_blocks_ne hw2 hge)
    have e3 : Sem.readVal prog.tags m3 gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))) (.int .i32) =
        Sem.readVal prog.tags m2 gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((28 : Nat) : Int))) (.int .i32) := by
      by_cases hhg : hb = gw.gzBid
      · subst hhg
        have h0 := hgzhb rfl; subst h0
        exact readVal_eq_of_memMutRange (tags := prog.tags) (os := os0) (memMutRange_of_writeVal_int hgb2 hw3) hgb2 hge (by decide)
          (Or.inl (by decide))
      · exact readVal_congr_block_gz prog.tags (writeVal_blocks_ne hw3 (Ne.symm hhg))
    rw [e3, e2, e1]; exact hfd0
  have herr3 : ValidErrno m3 os := ⟨eblk3, by rw [herrEq]; exact heb3, hebm3.2.2.1.trans hep,
    by rw [hebm3.2.2.2.1, hek]; decide, by rw [hebm3.1, hes]; exact Nat.le_refl _⟩
  obtain ⟨HB, HD⟩ := HP m os gw bb bo len' hb hoff m1 m2 m3 _ hpre0 hbo hstr hw1 hw2 hw3 hfd3
  show vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) _ _
    (gzLoadLoopStmt (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags) ::
      ((gzLoadBodyList (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags)).drop 6).headD .nop ::
      (gzLoadBodyList (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags)).drop 7)
  rw [vcStmtListGen_cons_mk]
  exact gzLoad_loop h hfd3 hgz3 (by rw [herrEq]; exact hge) hgzs hbb3 (hbbm3.2.2.1.trans hbbrw)
    (by rw [hbbm3.1]; exact hbo_in) (by rw [herrEq]; exact hbbe) hbbs hgzbb hcell3 (by rw [herrEq]; exact hhe)
    hhbs hhbb hgzhb herr3 (by rw [herrEq]; exact herrs) hrd3 hbo hstr hc hsym hret hpt hva hcpre hpost
    (fun mc osc hv gv v m' os' a1 a2 a3 a4 a5 a6 => HB mc osc hv gv v m' os' a1 a2 a3 a4 a5 a6)
    (fun mc osc hv gv rv a1 a2 a3 a4 a5 => HD mc osc hv gv rv a1 a2 a3 a4 a5)

end Zlib.Proof
