import Zlib.Proof.Deflate.Api.Base
import Zlib.Proof.Gzlib.Core

/-!
# `deflatePending` (`ContractSafe`) (`Zlib.Proof.DeflateApiPending`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Writing an `unsigned` value into a `TypedCell` of type `unsigned`. -/
theorem writeVal_u32_cell {tags : TypeEnv} {m : Mem} {os : OSState} {lb : BlockId} {loff : Int64}
    {lblk : Block} (bv : BitVec IntKind.u32.bits)
    (hlb : m.blocks lb = some lblk) (hp : lblk.perm = .rw)
    (hin : Mem.inBounds lblk loff (sizeofTy tags (.int .u32)) = true)
    (hal : Mem.isAligned lblk loff (alignofTy tags (.int .u32)) = true) :
    ∃ m2, Sem.writeVal m lb loff (.int .u32) (.int .u32 bv) = some m2 ∧
      LocalEffect m m2 os os [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)]
        (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hal1 : Mem.isAligned lblk loff IntKind.u32.align = true := by
    simpa [Mem.isAligned, alignofTy_int] using hal
  have hin1 : Mem.inBounds lblk loff
      (Mem.encodeInt .u32 (BitVec.ofInt IntKind.u32.bits (bv.toNat : Int))).length = true := by
    rw [encodeInt_length]; simpa [Mem.inBounds, sizeofTy_int] using hin
  obtain ⟨m2, hwb⟩ := writeBytes_eq_some hlb hp hin1
  refine ⟨m2, ?_, ?_⟩
  · unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, CTy.unqual, CTy.intKind?, hlb, hal1,
      valAsInt?, IntKind.signed, ↓reduceIte, guard, bind, Option.bind]
    first | exact hwb | (simp only [pure, Pure.pure]; exact hwb) | simpa using hwb
  · have h := writeBytes_localEffect (os := os) hwb
    rw [encodeInt_length] at h; exact h

/-- Composition of two pure-range effects. -/
theorem LocalEffect.trans_pure {m1 m2 m3 : Mem} {os : OSState}
    {mr1 mr2 : List (BlockId × Nat × Nat)}
    (h12 : LocalEffect m1 m2 os os mr1 (fun _ => False) (fun _ => False) (fun _ => False))
    (h23 : LocalEffect m2 m3 os os mr2 (fun _ => False) (fun _ => False) (fun _ => False)) :
    LocalEffect m1 m3 os os (mr1 ++ mr2) (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hr := h12.trans h23
  rcases hr with ⟨hn, _, hp, hm, _, hal⟩
  refine ⟨hn, rfl,
    fun x hs hnt _ _ => hp x hs hnt (by rintro (h | h | ⟨_, h⟩) <;> exact False.elim h) (by rintro (h | ⟨h, _⟩) <;> exact False.elim h),
    fun x bx hbx htm _ => by
      obtain ⟨bx', hbx', hmeta, hbytes⟩ := hm x bx hbx
        (htm.imp id fun h => False.elim h) (by rintro (h | ⟨h, _⟩) <;> exact False.elim h)
      exact ⟨bx', hbx', hmeta, fun _ i hni => hbytes (by rintro (h | h | ⟨_, h⟩) <;> exact False.elim h) i hni⟩,
    fun _ h => False.elim h,
    fun x bx hnx hs2 => by
      obtain ⟨hg, hlt, hdisj⟩ := hal x bx hnx hs2
      exact ⟨hg, hlt, hdisj.imp id fun ⟨ha, _⟩ => by rcases ha with ⟨h, _⟩ | h <;> exact False.elim h⟩⟩

theorem writeVal_int_eff {m m2 : Mem} {os : OSState} {lb : BlockId} {loff : Int64} {lblk : Block}
    {k : IntKind} {bv : BitVec k.bits}
    (hlb : m.blocks lb = some lblk) (hwr : Sem.writeVal m lb loff (.int k) (.int k bv) = some m2) :
    LocalEffect m m2 os os [(lb, loff.toInt.toNat, loff.toInt.toNat + k.bytes)]
      (fun _ => False) (fun _ => False) (fun _ => False) := by
  unfold Sem.writeVal at hwr
  simp only [CTy.isConst, hlb, CTy.unqual, CTy.intKind?, valAsInt?, bind, Option.bind,
    guard, Pure.pure] at hwr
  dsimp at hwr
  have hal : Mem.isAligned lblk loff k.align = true := by
    cases hg : Mem.isAligned lblk loff k.align
    · simp [hg] at hwr
    · rfl
  simp only [hal, ↓reduceIte] at hwr
  have hwb : m.writeBytes lb loff (Mem.encodeInt k bv) = some m2 := by
    have heq : BitVec.ofInt k.bits (if k.signed then bv.toInt else (bv.toNat : Int)) = bv := by
      by_cases hs : k.signed <;> simp [hs]
    simpa [heq] using hwr
  have h := writeBytes_localEffect (os := os) hwb
  rwa [encodeInt_length] at h

theorem writeVal_u32_ne_none {tags : TypeEnv} {m : Mem} {os : OSState} {lb : BlockId} {loff : Int64} {lblk : Block}
    (hlb : m.blocks lb = some lblk) (hp : lblk.perm = .rw)
    (hin : Mem.inBounds lblk loff (sizeofTy tags (.int .u32)) = true)
    (hal : Mem.isAligned lblk loff (alignofTy tags (.int .u32)) = true) (bv : BitVec IntKind.u32.bits) :
    Sem.writeVal m lb loff (.int .u32) (.int .u32 bv) ≠ none := by
  intro h0
  obtain ⟨m2, hw, _⟩ := writeVal_u32_cell (os := os) bv hlb hp hin hal
  rw [hw] at h0; cases h0

set_option hygiene false in
/-- `if (bits != Z_NULL) *bits = strm->state->bi_valid;` for non-null `bits`. -/
macro "bits_write" : tactic => `(tactic| (
  dapi_steps
  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
  vc_step; vc_step
  refine vcExprR_strm_state_int (hs_strm0.of_blocks_eq (hmu.2 sb)) rfl (FieldVals.set_self _ _ _)
    ⟨stblk, (hmu.2 dw.stBid).trans hstb⟩ hfl_bv rfl rfl
    (by exact (readVal_eq_of_blocks_eq prog.tags (hmu.2 dw.stBid) _ _).trans hbv_rv) ?_
  dapi_steps
  have hlb1 : m_chk.blocks lb = some lblk := (hmu.2 lb).trans hlb
  obtain ⟨mb2, hwrb, heffb⟩ := writeVal_i32_cell (os := os) (BitVec.ofInt IntKind.i32.bits bvl) hlb1 hlp hlin hlal
  refine ⟨⟨lblk, hlb1⟩, (fun _ h => by cases h), ?_⟩
  dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual,
    CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed]
  simp only [↓reduceIte, BitVec.ofInt_toInt]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [hwrb]
  dapi_steps
  have heff1 : LocalEffect m mb2 os os [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.step_roExt_left (MemUnchanged.roExt hmu) heffb
  have hmr1 : ∀ pp, PendRanges pp (.ptr lb loff) [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)] :=
    fun _ rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨lb, loff, rfl, rfl, rfl, rfl⟩
  have hrw1 : ∀ lb' loff', Val.ptr lb loff = .ptr lb' loff' → ∃ blk, m.blocks lb' = some blk ∧ blk.perm = .rw :=
    fun _ _ he => by injection he with e1 _; subst e1; exact ⟨lblk, hlb, hlp⟩
  have hkb : ∀ x, x ≠ lb → (m_chk.blocks x).isSome = true → mb2.blocks x = m_chk.blocks x :=
    fun x hne hs => heffb.2.2.1 x hs (fun ⟨r, hr, hrx⟩ => by
      simp only [List.mem_singleton] at hr; subst hr; exact hne hrx.symm) id id))

set_option hygiene false in
/-- Tail of `deflatePending` after the optional `*bits` write, for non-null `pending`. -/
macro "pend_tail" : tactic => `(tactic| (
  vc_step; vc_step
  refine vcExprR_strm_state_int hs1 rfl (FieldVals.set_self _ _ _) ⟨_, hst1⟩ hfl_pend rfl rfl hrvp1 ?_
  dapi_steps
  unfold vcAssignPlaceFinish
  dsimp only [Sem.assignOpToBin?, isAggTy, CTy.unqual]
  refine ⟨⟨_, hpb1⟩, (fun _ h => by cases h), ?_⟩
  dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual,
    CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, ?_⟩
  split
  · next m2 hwr2 =>
    have heff2 := writeVal_int_eff (os := os) hpb1 hwr2
    have hrd2 := readVal_writeVal_same_int prog.tags hpb1 hwr2
    obtain ⟨pblk2, hpb2, hmeta2, _⟩ := heff2.2.2.2.1 pb _ hpb1 (Or.inl ⟨_, .head _, rfl⟩) id
    have hkeep2 : ∀ x, x ≠ pb → (m1.blocks x).isSome = true → m2.blocks x = m1.blocks x :=
      fun x hne hs => heff2.2.2.1 x hs (fun ⟨r, hr, hrx⟩ => by
        simp only [List.mem_singleton] at hr; subst hr; exact hne hrx.symm) id id
    have hst2 : m2.blocks dw.stBid = m1.blocks dw.stBid := hkeep2 _ (Ne.symm hpb_st) (by simp [hst1])
    have hmut2 : MemMutRange m1 m2 pb poff.toInt.toNat (poff.toInt.toNat + 4) :=
      LocalEffect.to_memMutRange heff2 (fun x hx => by
        by_cases he : x = pb
        · subst x; rw [hpb1] at hx; cases hx
        · rw [writeVal_blocks_ne hwr2 he, hx])
    have hs2 : StructAt prog.tags m2 sb soff zStreamSchema true
        (FieldVals.empty.set "state" (.ptr dw.stBid 0)) := by
      by_cases he : sb = pb
      · subst pb
        apply hs1.of_memMut_disjoint hmut2
        simp only [Zlib.Spec.DisjointByteRanges, ne_eq, not_true_eq_false, false_or] at hpb_sep
        have hso : 0 ≤ soff.toInt := by obtain ⟨_, _, _, hin, _⟩ := hs1.cell; exact (inBounds_iff.mp hin).1
        have hpo : 0 ≤ poff.toInt := (inBounds_iff.mp hpin1).1
        change poff.toInt.toNat + 4 ≤ soff.toInt.toNat ∨ soff.toInt.toNat + zStreamSchema.size ≤ poff.toInt.toNat
        have hsz : zStreamSchema.size = 112 := rfl
        rw [hsz]
        omega
      · exact hs1.of_memMut_ne hmut2 he
    have heffA : LocalEffect m m2 os os (mr1 ++ [(pb, poff.toInt.toNat, poff.toInt.toNat + IntKind.u32.bytes)])
        (fun _ => False) (fun _ => False) (fun _ => False) := LocalEffect.trans_pure heff1 heff2
    have hrngA : PendRanges (.ptr pb poff) _ (mr1 ++ [(pb, poff.toInt.toNat, poff.toInt.toNat + IntKind.u32.bytes)]) :=
      fun rg hrg => by
        rcases List.mem_append.mp hrg with hh | hh
        · exact hmr1 rg hh
        · simp only [List.mem_singleton] at hh; subst hh; exact Or.inr ⟨pb, poff, rfl, rfl, rfl, rfl⟩
    dapi_steps
    unfold vcReadDerefPlace
    dsimp only [CTy.unqual]
    refine ⟨rfl, ⟨_, hpb2⟩, (fun _ h => by cases h), ?_⟩
    rw [hrd2]; dsimp only
    refine vcExprR_strm_state_int hs2 rfl (FieldVals.set_self _ _ _) ⟨_, hst2.trans hst1⟩
      hfl_pend rfl rfl ((readVal_eq_of_blocks_eq prog.tags hst2 _ _).trans hrvp1) ?_
    dapi_steps
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · dapi_steps
      unfold vcAssignPlaceFinish
      dsimp only [Sem.assignOpToBin?, isAggTy, CTy.unqual]
      refine ⟨⟨by decide, by decide⟩, ⟨_, hpb2⟩, (fun _ h => by cases h), ?_⟩
      dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual,
        CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨_, rfl⟩, ?_⟩
      have hpin2 : Mem.inBounds pblk2 poff (sizeofTy prog.tags (.int .u32)) = true := by
        simpa [Mem.inBounds, hmeta2.1] using hpin1
      have hpal2 : Mem.isAligned pblk2 poff (alignofTy prog.tags (.int .u32)) = true := by
        simpa [Mem.isAligned, hmeta2.2.2.2.2] using hpal1
      split
      · next m3 hwr3 =>
        have heff3 := writeVal_int_eff (os := os) hpb2 hwr3
        dapi_steps
        have heffB := LocalEffect.trans_pure heffA heff3
        exact ⟨⟨by decide, by decide⟩, rfl,
          InflateAux.LibGlobalsOk.of_localEffect_rw hlib heffB (pendRanges_rw (fun rg hrg => by
            rcases List.mem_append.mp hrg with hh | hh
            · exact hrngA rg hh
            · simp only [List.mem_singleton] at hh; subst hh; exact Or.inr ⟨pb, poff, rfl, rfl, rfl, rfl⟩)
            (fun pb' poff' he => by injection he with e1 _; subst e1; exact ⟨pblk, hpb, hpp⟩) hrw1),
          .ptr sb soff, .ptr pb poff, _, _, rfl, rfl,
          Or.inr ⟨sb, soff, _, rfl, heffB, fun rg hrg => by
            rcases List.mem_append.mp hrg with hh | hh
            · exact hrngA rg hh
            · simp only [List.mem_singleton] at hh; subst hh; exact Or.inr ⟨pb, poff, rfl, rfl, rfl, rfl⟩⟩⟩
      · next hnone => exact absurd hnone (writeVal_u32_ne_none (os := os) hpb2 (hmeta2.2.2.1.trans hpp1) hpin2 hpal2 _)
    · dapi_steps
      exact ⟨rfl,
        InflateAux.LibGlobalsOk.of_localEffect_rw hlib heffA (pendRanges_rw hrngA
          (fun pb' poff' he => by injection he with e1 _; subst e1; exact ⟨pblk, hpb, hpp⟩) hrw1),
        .ptr sb soff, .ptr pb poff, _, _, rfl, rfl, Or.inr ⟨sb, soff, _, rfl, heffA, hrngA⟩⟩
  · next hnone => exact absurd hnone (writeVal_u32_ne_none (os := os) hpb1 hpp1 hpin1 hpal1 _)))

def DeflatePendingPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr pendPtr bitsPtr, args = [strmPtr, pendPtr, bitsPtr] ∧
    (strmPtr = .null ∨
     ∃ sb soff dw, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       DeflateStateInv prog.tags gEnv m strmPtr dw ∧
       (pendPtr = .null ∨ (TypedCell prog.tags m pendPtr (.int .u32) ∧
          ∀ pb poff, pendPtr = .ptr pb poff → pb ≠ dw.stBid ∧ Zlib.Spec.DisjointByteRanges pb poff 4 sb soff 112)) ∧
       (bitsPtr = .null ∨ (TypedCell prog.tags m bitsPtr (.int .i32) ∧
          ∀ lb loff, bitsPtr = .ptr lb loff → lb ≠ dw.stBid ∧ Zlib.Spec.DisjointByteRanges lb loff 4 sb soff 112)))

def PendRanges (pendPtr bitsPtr : Val) (mr : List (BlockId × Nat × Nat)) : Prop :=
  ∀ rg ∈ mr, (∃ lb loff, bitsPtr = .ptr lb loff ∧ rg.1 = lb ∧
    rg.2.1 = loff.toInt.toNat ∧ rg.2.2 = loff.toInt.toNat + 4) ∨
    (∃ pb poff, pendPtr = .ptr pb poff ∧ rg.1 = pb ∧
      rg.2.1 = poff.toInt.toNat ∧ rg.2.2 = poff.toInt.toNat + 4)

/-- Effect-blocks of `PendRanges` are `.rw` user cells. -/
theorem pendRanges_rw {m : Mem} {pendPtr bitsPtr : Val} {mr : List (BlockId × Nat × Nat)}
    (hr : PendRanges pendPtr bitsPtr mr)
    (hp : ∀ pb poff, pendPtr = .ptr pb poff → ∃ blk, m.blocks pb = some blk ∧ blk.perm = .rw)
    (hb : ∀ lb loff, bitsPtr = .ptr lb loff → ∃ blk, m.blocks lb = some blk ∧ blk.perm = .rw) :
    ∀ rg ∈ mr, ∃ blk, m.blocks rg.1 = some blk ∧ blk.perm = .rw := by
  intro rg hrg
  rcases hr rg hrg with ⟨lb, loff, h1, h2, _, _⟩ | ⟨pb, poff, h1, h2, _, _⟩
  · rw [h2]; exact hb lb loff h1
  · rw [h2]; exact hp pb poff h1

def DeflatePendingPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr pendPtr bitsPtr r, args = [strmPtr, pendPtr, bitsPtr] ∧ ret = .int .i32 r ∧
    (MemBlocksUnchanged m m' ∨
     ∃ sb soff mr, strmPtr = .ptr sb soff ∧
       LocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False) ∧
       PendRanges pendPtr bitsPtr mr)

def deflatePendingAnn : AnnStmt :=
  annotateCStmt {} deflateTU_fn_deflatePending.body

theorem deflatePendingAnn_erase :
    deflatePendingAnn.erase = deflateTU_fn_deflatePending.body :=
  erase_annotateCStmt {} deflateTU_fn_deflatePending.body

theorem deflatePending_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (chkSpecs h userExt)
      deflateTU_fn_deflatePending deflatePendingAnn
      (DeflatePendingPre prog gEnv m0 os0) (DeflatePendingPost prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, pendPtr, bitsPtr, rfl, hst_or⟩
  dsimp only [deflateTU_fn_deflatePending, deflatePendingAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk,
    vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [chkSpecs_ctr h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  dapi_steps
  rcases hst_or with rfl | ⟨sb, soff, dw, rfl, htc, hdw, hpend_or, hbits_or⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨by decide, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [DeflateStateCheckReady, readField?] at hbad
    subst hrv1
    exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', .null, pendPtr, bitsPtr, _, rfl, rfl, Or.inl hmu⟩,
      fun hc => False.elim (hc (by decide))⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] =
          some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨(fun hbad => by cases hbad),
      ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, hdw.1.toStateCheckReady⟩⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · rcases hbad with hbad | hbad | hbad | hbad
        · cases hbad
        · rw [hdw.1.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.1] at hbad; cases hbad
      · exact hr
    subst hrv0
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hok_s := zStreamLayoutOK_of_init h
    have hok_d := internalStateLayoutOK_of_init h
    rcases hdw.1 with ⟨_, hhst, hst_f, _, _, _, _, _, _, _, _, _, _, hpbuf, _⟩
    rcases hpbuf with ⟨_, _, _, pend, _, _, _, _, _, _, bvl, _, _,
      _, _, _, _, r_pend, _, _, _, _, _, _, _, r_bv, _⟩
    obtain ⟨_, _, hbv_rv⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_bv
    have hfl_bv : fieldLayout? prog.tags (.structTy "internal_state") "bi_valid" = some (5940, .int .i32) :=
      hok_d.fieldLayoutSome ⟨"bi_valid", 5940, .int .i32, 4, 4⟩
        (StructSchema.field?_mem (fld := "bi_valid") (by deflate_schema_field_tac)).1
    obtain ⟨_, hpend_rv⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) (by rfl) r_pend
    have hfl_pend : fieldLayout? prog.tags (.structTy "internal_state") "pending" = some (40, .typedef "ulg" (.int .u64)) :=
      hok_d.fieldLayoutSome ⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩
        (StructSchema.field?_mem (fld := "pending") (by deflate_schema_field_tac)).1
    have hrv_st := readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hst_f
    have hs_strm0 := (typedCell_to_structAt_zStream h htc).withField (fld := "state")
      (by deflate_schema_field_tac) (by exact hrv_st)
    obtain ⟨stblk, hstb, _⟩ := hhst
    obtain ⟨sblk, hsblk⟩ : ∃ sblk, m.blocks sb = some sblk := by
      rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
    rcases hpend_or with rfl | ⟨⟨pb, poff, pblk, rfl, hpb, hpp, hpin, hpal⟩, hpdis⟩
    · rcases hbits_or with rfl | ⟨⟨lb, loff, lblk, rfl, hlb, hlp, hlin, hlal⟩, hldis⟩
      · dapi_steps
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        dapi_steps
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        dapi_steps
        exact ⟨rfl, hlib', .ptr sb soff, .null, .null, 0, rfl, rfl, Or.inl hmu⟩
      · bits_write
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        dapi_steps
        exact ⟨rfl, InflateAux.LibGlobalsOk.of_localEffect_rw hlib heff1 (pendRanges_rw (hmr1 .null)
            (fun _ _ h => by cases h) hrw1),
          .ptr sb soff, .null, .ptr lb loff, 0, rfl, rfl, Or.inr ⟨sb, soff, _, rfl, heff1, hmr1 .null⟩⟩
    · obtain ⟨hpb_st, hpb_sep⟩ := hpdis pb poff rfl
      rcases hbits_or with rfl | ⟨⟨lb, loff, lblk, rfl, hlb, hlp, hlin, hlal⟩, hldis⟩
      · dapi_steps
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        dapi_steps
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        have hs1 := hs_strm0.of_blocks_eq (hmu.2 sb)
        have hst1 : m_chk.blocks dw.stBid = some stblk := (hmu.2 dw.stBid).trans hstb
        have hrvp1 := (readVal_eq_of_blocks_eq prog.tags (hmu.2 dw.stBid) _ _).trans hpend_rv
        have hpb1 : m_chk.blocks pb = some pblk := (hmu.2 pb).trans hpb
        have hpp1 := hpp
        have hpin1 := hpin
        have hpal1 := hpal
        have hsb1 : m_chk.blocks sb = some sblk := (hmu.2 sb).trans hsblk
        have heff1 : LocalEffect m m_chk os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
          LocalEffect.of_roExt (MemUnchanged.roExt hmu)
        have hmr1 : PendRanges (.ptr pb poff) Val.null [] := fun _ h => by cases h
        have hrw1 : ∀ lb loff, (Val.null : Val) = .ptr lb loff → ∃ blk, m.blocks lb = some blk ∧ blk.perm = .rw :=
          fun _ _ h => by cases h
        generalize hmr : ([] : List (BlockId × Nat × Nat)) = mr1 at heff1 hmr1
        generalize hm1 : m_chk = m1 at *
        pend_tail
      · obtain ⟨hlb_st, hlb_sep⟩ := hldis lb loff rfl
        bits_write
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        have hpbc : m_chk.blocks pb = some pblk := (hmu.2 pb).trans hpb
        obtain ⟨pblk1, hpb1, hmeta_p⟩ : ∃ pblk1, mb2.blocks pb = some pblk1 ∧ BlockMetaEq pblk pblk1 := by
          by_cases htm : TouchesBlock [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)] pb
          · obtain ⟨b', hb', hm', _⟩ := heffb.2.2.2.1 pb pblk hpbc (Or.inl htm) id
            exact ⟨b', hb', hm'⟩
          · exact ⟨pblk, (heffb.2.2.1 pb (by simp [hpbc]) htm id id).trans hpbc, BlockMetaEq.refl pblk⟩
        have hpp1 : pblk1.perm = .rw := hmeta_p.2.2.1.trans hpp
        have hpin1 : Mem.inBounds pblk1 poff (sizeofTy prog.tags (.int .u32)) = true := by
          simpa [Mem.inBounds, hmeta_p.1] using hpin
        have hpal1 : Mem.isAligned pblk1 poff (alignofTy prog.tags (.int .u32)) = true := by
          simpa [Mem.isAligned, hmeta_p.2.2.2.2] using hpal
        have hsbc : m_chk.blocks sb = some sblk := (hmu.2 sb).trans hsblk
        have hstc : m_chk.blocks dw.stBid = some stblk := (hmu.2 dw.stBid).trans hstb
        have hmutb : MemMutRange m_chk mb2 lb loff.toInt.toNat (loff.toInt.toNat + 4) :=
          LocalEffect.to_memMutRange heffb (fun x hx => by
            by_cases he : x = lb
            · subst x; rw [hlb1] at hx; cases hx
            · rw [writeVal_blocks_ne hwrb he, hx])
        have hs0 := hs_strm0.of_blocks_eq (hmu.2 sb)
        have hs1 : StructAt prog.tags mb2 sb soff zStreamSchema true
            (FieldVals.empty.set "state" (.ptr dw.stBid 0)) := by
          by_cases he : sb = lb
          · subst lb
            apply hs0.of_memMut_disjoint hmutb
            simp only [Zlib.Spec.DisjointByteRanges, ne_eq, not_true_eq_false, false_or] at hlb_sep
            have hso : 0 ≤ soff.toInt := by obtain ⟨_, _, _, hin, _⟩ := hs0.cell; exact (inBounds_iff.mp hin).1
            have hlo : 0 ≤ loff.toInt := (inBounds_iff.mp hlin).1
            have hsz : zStreamSchema.size = 112 := rfl
            rw [hsz]
            omega
          · exact hs0.of_memMut_ne hmutb he
        have hst1 : mb2.blocks dw.stBid = some stblk := (hkb _ (Ne.symm hlb_st) (by simp [hstc])).trans hstc
        have hrvp1 := (readVal_eq_of_blocks_eq prog.tags (hst1.trans hstb.symm) _ _).trans hpend_rv
        have hmr1' := hmr1 (.ptr pb poff)
        clear hmr1
        generalize hmr : [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)] = mr1 at heff1 hmr1'
        generalize hm1 : mb2 = m1 at *
        have hmr1 := hmr1'
        pend_tail

noncomputable def deflatePendingSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflatePending
      (DeflatePendingPre prog gEnv m0 os0) (DeflatePendingPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (chkSpecs h userExt)
    deflateTU_fn_deflatePending deflatePendingAnn
    (DeflatePendingPre prog gEnv m0 os0) (DeflatePendingPost prog gEnv m0 os0)
    h.prog_fns_deflatePending deflatePendingAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflatePending] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, pp0, bp0, rfl, hpre_or⟩ ⟨hos, _, sp1, pp1, bp1, r, hargs1, _, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1 ha2 ha3 hos
      rcases hpost_or with hmu | ⟨sb, so, mr, rfl, heff, hmr⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨_, _, _, _, _, _, hpo, hbo⟩
        · cases hbad
        refine ⟨mr, (fun _ => False), (fun _ => False), (fun _ => False), heff, fun x hx => ⟨?_, id⟩⟩
        rintro ⟨rg, hrg, hrx⟩
        rcases hmr rg hrg with ⟨lb, loff, hl_eq, hrb, _, _⟩ | ⟨pb, poff, hp_eq, hrb, _, _⟩
        · rcases hbo with hbad | ⟨⟨_, _, lblk, hpt, hlb, _⟩, _⟩
          · rw [hbad] at hl_eq; cases hl_eq
          rw [hl_eq] at hpt; injection hpt with h1 _; subst h1
          exact hslot.not_mem_of_some hlb (hrb ▸ hrx ▸ hx)
        · rcases hpo with hbad | ⟨⟨_, _, pblk, hpt, hpb, _⟩, _⟩
          · rw [hbad] at hp_eq; cases hp_eq
          rw [hp_eq] at hpt; injection hpt with h1 _; subst h1
          exact hslot.not_mem_of_some hpb (hrb ▸ hrx ▸ hx))
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, pp, bp, r, hargs, hret, hdisj⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, pp, bp, r, hargs, hret, hdisj.imp
        (fun hmu => ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩)
        (fun ⟨sb, so, mr, h1, heff, hmr⟩ => ⟨sb, so, mr, h1, heff.post_ext hle hblks, hmr⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, pp, bp, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, pp, bp, rfl, hor.imp id fun ⟨sb, so, dw, h1, htc, hdw, hpo, hbo⟩ => ?_⟩
      subst h1
      have hsb : ∃ sblk, m_clean.blocks sb = some sblk := by
        rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
      exact ⟨sb, so, dw, rfl, TypedCell.slot hslot htc, DeflateStateInv.slot hslot hsb hdw,
        hpo.imp id (fun ⟨ht, hd⟩ => ⟨TypedCell.slot hslot ht, hd⟩),
        hbo.imp id (fun ⟨ht, hd⟩ => ⟨TypedCell.slot hslot ht, hd⟩)⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, sp0, pp0, bp0, rfl, _⟩ ⟨rfl, hlib_a, sp1, pp1, bp1, r, hargs1, hret, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1 ha2 ha3
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, pp0, bp0, r, rfl, hret, ?_⟩
      rcases hpost_or with hmu | ⟨sb, so, mr, h1, heff, hmr⟩
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · exact Or.inr ⟨sb, so, mr, h1, heff.post_drop hslot (fun _ _ h => False.elim h), hmr⟩)
    (deflatePending_vcFn h userExt)

theorem pending_field_frame {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {sb : BlockId} {so : Int64} {mr : List (BlockId × Nat × Nat)}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (heff : LocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (cell : TypedCell prog.tags m (.ptr sb so) (.structTy "z_stream_s"))
    (hne : sb ≠ os.errnoBlk)
    (hdisj : ∀ rg ∈ mr, rg.1 = sb → rg.2.2 ≤ so.toInt.toNat ∨ so.toInt.toNat + 112 ≤ rg.2.1)
    {fld : String} {fd : FieldDesc} (hfd : zStreamSchema.field? fld = some fd) :
    readField? prog.tags m' (.ptr sb so) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb so) "z_stream_s" fld := by
  have layout := zStreamLayoutOK_of_init h
  obtain ⟨_, _, blk, hp, hb, _, hin, _⟩ := cell
  cases hp
  obtain ⟨hmem, _⟩ := StructSchema.field?_mem hfd
  have hfits := (layout.fieldMeta hmem).2.1
  have hsize := (layout.fieldSizesAligns fd hmem).1
  have hschema : zStreamSchema.size = 112 := rfl
  rw [hschema] at hfits
  have hf := layout.fieldLayout?_some (sty := .structTy "z_stream_s") rfl hfd
  have hlim := blk.sizeLt
  rw [ptrDiffLimit_val] at hlim
  have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := layout.sizeEq
  rw [hsz] at hin
  have hbnd := inBounds_iff.mp hin
  have ho : (Int64.ofInt (so.toInt + (fd.off : Int))).toInt = so.toInt + (fd.off : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  apply Zlib.Proof.GzlibCore.readField?_eq_of_osLocalEffect_ranges (LocalEffect.to_osLocalEffect heff)
    hb hne (fun x => x) (fun _ => rfl) hf
  · rw [ho]; omega
  · intro rg hrg hrb
    have hd := hdisj rg hrg hrb
    rw [ho, hsize]
    rcases hd with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem deflatePending_publicPre {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {v : ClientView} {owned : BlockSet} {args : List Val}
    (lib : InitLibzAllProps prog gEnv m0 os0)
    (inv : ZlibInv prog gEnv m0 os0 v owned m os)
    (pre : deflatePending_contract.pre prog.tags owned v m args)
    (typed : ArgsWellTyped prog deflatePending_contract.paramTys deflatePending_contract.variadic args) :
    DeflatePendingPre prog gEnv m0 os0 m os args := by
  obtain ⟨strm, pend, bits, rfl, _, _, _⟩ := argsWellTyped_3 typed
  rcases pre with ⟨hsa, ⟨hopt_p, hdisj_p, hpd_p⟩, hopt_b, hdisj_b, hpd_b⟩
  refine ⟨inv.toLibGlobalsOk, strm, pend, bits, rfl, ?_⟩
  rcases hsa with rfl | ⟨⟨sb, so, rfl, hhas⟩, htc, _⟩
  · exact Or.inl rfl
  · obtain ⟨dw, hdw, _, hown, _⟩ := ZlibInv.lookup_deflate inv hhas
    have hst_own : owned dw.stBid := hown _ (by simp [DeflateWitness.ownedList])
    refine Or.inr ⟨sb, so, dw, rfl, htc, hdw, hopt_p.imp id fun ht => ⟨ht, fun pb poff he => ?_⟩,
      hopt_b.imp id fun ht => ⟨ht, fun lb loff he => ?_⟩⟩
    · subst he
      refine ⟨fun heq => hdisj_p pb rfl (heq ▸ hst_own), ?_⟩
      have hs : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init lib).sizeEq
      have hp : sizeofTy prog.tags (.int .u32) = 4 := sizeofTy_int _ _
      rw [hp, hs] at hpd_p
      simpa [SeparatedSlices] using hpd_p
    · subst he
      refine ⟨fun heq => hdisj_b lb rfl (heq ▸ hst_own), ?_⟩
      have hs : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init lib).sizeEq
      have hp : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ _
      rw [hp, hs] at hpd_b
      simpa [SeparatedSlices] using hpd_b

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Deflate.deflatePending_contract`. -/
theorem deflatePending_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePending_contract := by
  let fspec := deflatePendingSpec h userExt
  refine vcCallSafeSpec_to_ContractSafe h.prog_fns_deflatePending rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_deflatePending rfl
    (fun p hp => by simp [deflateTU_fn_deflatePending] at hp; rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    fspec.spec.toSafeSpec fspec.sym_eq fspec.variadic_eq fspec.retTy_eq
    (by dsimp only [CallSpec.toSafeSpec]; rw [fspec.paramTys_eq])
    (fun _ _ _ _ _ hInv hcp hawt _ _ => deflatePending_publicPre h hInv hcp hawt)
    (fun v owned m os args ret m' os' hInv hcp hawt hdo hmodStream hpo => ?_)
  obtain ⟨strm, pend, bits, rfl, _, _, _⟩ := argsWellTyped_3 hawt
  dsimp only [CallSpec.toSafeSpec] at hpo; rw [fspec.post_eq] at hpo
  rcases hpo with ⟨rfl, _, strm1, pend1, bits1, r, hargs1, rfl, hpost_or⟩
  injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
  subst ha1 ha2 ha3
  rcases hpost_or with hmu | ⟨sb, so, mr, rfl, heff, hmr_ok⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), rfl, hInv.roExt (MemUnchanged.roExt hmu)⟩
  · rcases hcp with ⟨hsa, ⟨hopt_p, hdisj_p, hpd_p⟩, hopt_b, hdisj_b, hpd_b⟩
    rcases hsa with hbad | ⟨⟨sb', so', hbase, _⟩, hcell, _⟩
    · cases hbad
    injection hbase with h1 h2; subst h1 h2
    have hso0 : 0 ≤ so.toInt := by
      rcases hcell with ⟨_, _, _, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
    have hmr_rw : ∀ rg ∈ mr, ∃ blk, m.blocks rg.1 = some blk ∧ blk.perm = .rw := by
      intro rg hrg
      rcases hmr_ok rg hrg with ⟨lb, loff, rfl, hrb, _, _⟩ | ⟨pb, poff, rfl, hrb, _, _⟩
      · rcases hopt_b with hbad | ⟨_, _, lblk, hpt, hlb, hlp, _, _⟩
        · cases hbad
        cases hpt; exact ⟨lblk, hrb ▸ hlb, hlp⟩
      · rcases hopt_p with hbad | ⟨_, _, pblk, hpt, hpb, hpp, _, _⟩
        · cases hbad
        cases hpt; exact ⟨pblk, hrb ▸ hpb, hpp⟩
    have hmr_not_own : ∀ b, TouchesBlock mr b → ¬ owned b := by
      rintro b ⟨rg, hrg, hrb⟩; subst hrb
      rcases hmr_ok rg hrg with ⟨lb, loff, rfl, hrb, _, _⟩ | ⟨pb, poff, rfl, hrb, _, _⟩
      · exact hrb ▸ hdisj_b lb rfl
      · exact hrb ▸ hdisj_p pb rfl
    have hInv' := InflateAux.ZlibInv.mut_user_ranges
      (hmr_err := (fun ⟨rg, hrg, hrb⟩ => by
        rcases hmr_ok rg hrg with ⟨x, xo, rfl, hx, _, _⟩ | ⟨x, xo, rfl, hx, _, _⟩ <;>
          exact hdo (.ptr x xo) (by simp) x rfl (Or.inl (hx ▸ hrb))))
      hInv heff hmr_rw hmr_not_own
      (fun key k hbk => by
        by_cases hit : TouchesBlock mr key.1
        · have hms := hmodStream key k hbk (by
            obtain ⟨rg, hrg, hrb⟩ := hit
            rcases hmr_ok rg hrg with ⟨lb, loff, rfl, hblock, _, _⟩ | ⟨pb, poff, rfl, hblock, _, _⟩
            · simp [Zlib.Deflate.deflatePending_contract, writes, PtrBlock, ← hrb, hblock]
            · simp [Zlib.Deflate.deflatePending_contract, writes, PtrBlock, ← hrb, hblock])
          have hkey_eq : key = (sb, so) := by
            rcases hms.2 with harg | ⟨_, _, _, hmulti, _⟩
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq] at harg
              exact Prod.ext harg.1.symm harg.2.symm
            · exact False.elim (by simp [Zlib.Deflate.deflatePending_contract] at hmulti)
          subst hkey_eq
          have hne : sb ≠ os'.errnoBlk := by
            obtain ⟨rg, hrg, hrb⟩ := hit
            rcases hmr_ok rg hrg with ⟨lb, loff, rfl, hblock, _, _⟩ | ⟨pb, poff, rfl, hblock, _, _⟩
            · intro he
              exact hdo (.ptr lb loff) (by simp) lb rfl (Or.inl ((hblock.symm.trans hrb).trans he))
            · intro he
              exact hdo (.ptr pb poff) (by simp) pb rfl (Or.inl ((hblock.symm.trans hrb).trans he))
          have hdisj : ∀ rg ∈ mr, rg.1 = sb → rg.2.2 ≤ so.toInt.toNat ∨ so.toInt.toNat + 112 ≤ rg.2.1 := by
            intro rg hrg hrb
            rcases hmr_ok rg hrg with ⟨lb, loff, hb, hblock, hlo, hhi⟩ | ⟨pb, poff, hp, hblock, hlo, hhi⟩
            · subst hb
              have he : lb = sb := hblock.symm.trans hrb
              subst lb
              rcases hopt_b with hbad | ⟨_, _, blk, hpt, _, _, hin, _⟩
              · cases hbad
              cases hpt
              have h0 := (inBounds_iff.mp hin).1
              have layout := zStreamLayoutOK_of_init h
              have hs : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := layout.sizeEq
              have hw : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ _
              rw [hw, hs] at hpd_b
              simp [SeparatedSlices, Zlib.Spec.DisjointByteRanges, hrb] at hpd_b
              rw [hlo, hhi]
              omega
            · subst hp
              have he : pb = sb := hblock.symm.trans hrb
              subst pb
              rcases hopt_p with hbad | ⟨_, _, blk, hpt, _, _, hin, _⟩
              · cases hbad
              cases hpt
              have h0 := (inBounds_iff.mp hin).1
              have layout := zStreamLayoutOK_of_init h
              have hs : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := layout.sizeEq
              have hw : sizeofTy prog.tags (.int .u32) = 4 := sizeofTy_int _ _
              rw [hw, hs] at hpd_p
              simp [SeparatedSlices, Zlib.Spec.DisjointByteRanges, hrb] at hpd_p
              rw [hlo, hhi]
              omega
          right
          intro fld member
          have found : ∃ fd, zStreamSchema.field? fld = some fd := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
          obtain ⟨fd, hfd⟩ := found
          exact pending_field_frame h heff hcell hne hdisj hfd
        · exact Or.inl hit)
      (fun _ h => False.elim h)
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      mr, (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect heff,
      (fun b _ htm => by
        rcases htm with ⟨rg, hrg, hrb⟩ | h | h
        · subst hrb
          rcases hmr_ok rg hrg with ⟨lb, loff, rfl, hrb, _, _⟩ | ⟨pb, poff, rfl, hrb, _, _⟩
          · exact Or.inr (Or.inr (Or.inl ⟨.ptr lb loff, .tail _ (.head _), by simp [PtrBlock, hrb]⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨.ptr pb poff, .head _, by simp [PtrBlock, hrb]⟩))
        · exact False.elim h
        · exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), rfl, hInv'⟩

/-- Every actual return from the public call satisfies the closed body post. -/
theorem deflatePending_callPost {prog : Prog} {gEnv : Env} {m0 m m' : Mem}
    {os0 os os' : OSState} {v : ClientView} {owned : BlockSet} {args : List Val}
    {s0 : RunState} {rv : Val}
    (lib : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : ZlibInv prog gEnv m0 os0 v owned m os)
    (typed : ArgsWellTyped prog deflatePending_contract.paramTys deflatePending_contract.variadic args)
    (pre : deflatePending_contract.pre prog.tags owned v m args)
    (call : callState prog gEnv m os deflatePending_contract.fnName args = some s0)
    (ret : Star (Step prog zlibPointerConfig (zlibExt userExt)) s0 (.returned rv m' os')) :
    DeflatePendingPost prog gEnv m0 os0 m os args rv m' os' := by
  have hpre := deflatePending_publicPre lib inv pre typed
  obtain ⟨strm, pend, bits, rfl, _, _, _⟩ := argsWellTyped_3 typed
  let fspec := deflatePendingSpec lib userExt
  have hd : stepDet prog zlibPointerConfig s0 = some
      (.callFn fspec.spec.sym (.fnPtr fspec.spec.retTy fspec.spec.paramTys fspec.spec.variadic)
        ([strm, pend, bits].map (·, .void)) [] .returnVal gEnv [] m os (.stop fspec.spec.retTy)) := by
    change callState prog gEnv m os "deflatePending" [strm, pend, bits] = some s0 at call
    unfold callState at call
    simp only [lib.prog_fnProtos_deflatePending, bind, Option.bind, pure, Pure.pure] at call
    cases call
    rw [fspec.sym_eq, fspec.retTy_eq, fspec.paramTys_eq, fspec.variadic_eq]
    unfold stepDet
    simp only [fnDefSig, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil]
    rfl
  have hco : Sem.coerceCallArgs m fspec.spec.paramTys fspec.spec.variadic
      ([strm, pend, bits].map (·, .void)) = some [strm, pend, bits] := by
    rw [fspec.paramTys_eq, fspec.variadic_eq]
    apply coerceCallArgs_of_argsWellTyped (cParamTys := deflatePending_contract.paramTys)
      (by rfl) (argsWellTyped_to_haveCTy typed)
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    simp [deflateTU_fn_deflatePending] at hq
    rcases hq with rfl | rfl | rfl <;> simp [CTy.unqual]
  have hwp : WPTerm prog zlibPointerConfig (zlibExt userExt)
      (fun rv m' os' => DeflatePendingPost prog gEnv m0 os0 m os [strm, pend, bits] rv m' os') s0 := by
    apply fspec.spec.sound hd (by rw [fspec.retTy_eq, fspec.variadic_eq]; rfl)
      (by rw [fspec.paramTys_eq]) hco (by rw [fspec.pre_eq]; exact hpre)
    intro r m1 os1 hpost
    rw [fspec.post_eq] at hpost
    have hpost0 := hpost
    obtain ⟨_, _, _, _, _, rbits, _, rfl, _⟩ := hpost
    rw [fspec.retTy_eq]
    apply WPTerm.of_det_state (s' := .returned (.int .i32 rbits) m1 os1) _
    · exact WPTerm.returned hpost0
    · unfold stepDet
      simp [Cont.topRetTy, unwindReturn, deflateTU_fn_deflatePending,
        CTy.isVoid, CTy.unqual, ofIntCast, IntKind.signed, IntKind.bits]
      exact congrArg (Val.int .i32) (BitVec.ofInt_toInt (x := rbits))
  exact hwp.post ret

/-- A completed public `deflatePending` call preserves every byte of a live
slice disjoint from each output cell in the same allocation. The outputs may
alias each other; no disjointness condition is imposed between them. -/
theorem deflatePending_neighborFrame {prog : Prog} {gEnv : Env} {m0 m m' : Mem}
    {os0 os os' : OSState} {v : ClientView} {owned : BlockSet}
    {strm pending bits : Val} {s0 : RunState} {rv : Val}
    {b : BlockId} {blk : Block} {lo hi : Nat}
    (lib : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : ZlibInv prog gEnv m0 os0 v owned m os)
    (typed : ArgsWellTyped prog deflatePending_contract.paramTys deflatePending_contract.variadic
      [strm, pending, bits])
    (pre : deflatePending_contract.pre prog.tags owned v m [strm, pending, bits])
    (call : callState prog gEnv m os deflatePending_contract.fnName [strm, pending, bits] = some s0)
    (ret : Star (Step prog zlibPointerConfig (zlibExt userExt)) s0 (.returned rv m' os'))
    (live : m.blocks b = some blk)
    (apartPending : ∀ off, pending = .ptr b off → hi ≤ off.toInt.toNat ∨ off.toInt.toNat + 4 ≤ lo)
    (apartBits : ∀ off, bits = .ptr b off → hi ≤ off.toInt.toNat ∨ off.toInt.toNat + 4 ≤ lo) :
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ i, lo ≤ i → i < hi → blk'.bytes i = blk.bytes i := by
  have post := deflatePending_callPost lib userExt inv typed pre call ret
  rcases post with ⟨rfl, _, sp, pp, bp, r, hargs, _, result⟩
  injection hargs with hsp hrest
  injection hrest with hpp hbp
  injection hbp with hbp
  subst sp pp bp
  rcases result with unchanged | ⟨sb, soff, ranges, _, effect, hranges⟩
  · exact ⟨blk, (unchanged.2 b).trans live, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩
  · by_cases hit : TouchesBlock ranges b
    · obtain ⟨blk', hb, meta', hbytes⟩ := effect.2.2.2.1 b blk live (Or.inl hit) id
      refine ⟨blk', hb, meta', fun i hlo hhi => hbytes id i ?_⟩
      rintro ⟨rg, hrg, hrb, hlow, hhigh⟩
      rcases hranges rg hrg with ⟨lb, off, hptr, hb', hlo', hhi'⟩ | ⟨pb, off, hptr, hb', hlo', hhi'⟩
      · have eq : lb = b := hb'.symm.trans hrb
        have ptr : bits = .ptr b off := by simpa [eq] using hptr
        have apart := apartBits off ptr
        rw [hlo'] at hlow
        rw [hhi'] at hhigh
        omega
      · have eq : pb = b := hb'.symm.trans hrb
        have ptr : pending = .ptr b off := by simpa [eq] using hptr
        have apart := apartPending off ptr
        rw [hlo'] at hlow
        rw [hhi'] at hhigh
        omega
    · have heq := effect.2.2.1 b (by simp [live]) hit id id
      exact ⟨blk, heq.trans live, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩

end Zlib.Proof.DeflateApi
