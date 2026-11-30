import Zlib.Proof.Gzwrite.Wr.LargeC

/-! # `gz_write`, large-write loop body, part 2 (`Zlib.Proof.GzwriteWrLargeD`)

`state->strm.avail_in = n; ret = gz_comp(state, Z_NO_FLUSH);` with `next_in` in the user buffer (`GzCompPre`'s
input clause: readable for `n ≤ len` bytes, disjoint from the library blocks).  Continuation `GzwwLargeB5Hyp`:
`n -= avail_in; x.pos += n; len -= n; if (ret == -1) { … }`. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem gzww_structAt_readField' {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

theorem gzww_readable_shrink {m : Mem} {p : Val} {a b : Nat} (h : Readable m p a) (hle : b ≤ a) : Readable m p b := by
  obtain ⟨bb, off, blk, rfl, hb, hin, hby⟩ := h
  refine ⟨bb, off, blk, rfl, hb, ?_, fun i hi => hby i (by omega)⟩
  unfold Mem.inBounds at hin ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hin ⊢
  exact ⟨hin.1, by omega⟩

/-- Statements after `ret = gz_comp(state, Z_NO_FLUSH);` of the large-loop body. -/
def gzwwLargeBodyRest5 (L : Nat → Option LoopAnn) : List AnnStmt :=
  match gzwwLargeBody L with
  | .block ss => ss.drop 4
  | _ => []

theorem gzww_large_b3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    (hl1 : L 1 = some (gzwwLargeAnn (GzwwLargeP prog gEnv m0 os0)))
    {m : Mem} {os : OSState} {gw : GzWitness} {bufPtr : Val} {len l : BitVec 64} {roomV rt : Val}
    {m6 : Mem} {os6 : OSState} {gw6 : GzWitness} {mm : Mem} {oss : OSState} {nb : BitVec 32} {k' : ContPost}
    (F6 : FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m6 os6 gw6)
    (hP : GzwwLargeP prog gEnv m0 os0 gw.gzBid bufPtr len m6 os6 bufPtr l mm oss)
    (hb6 : gw6.gzBid = gw.gzBid) {userExt : ExtHandler}
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0))
    (hctr : contracts "gz_comp" = some Cc.spec.toCallContract) (hnb : nb.toNat ≤ l.toNat)
    (H5 : ∀ (m8 : Mem) (os8 : OSState) (gw8 : GzWitness) (r : BitVec 32) (a8 : Nat) (bb : BlockId) (o' : Int64),
      FrozenGzWriteStepPostCore false prog gEnv m0 os0 m6 os6 gw6 m8 os8 gw8 → gw8.gzBid = gw.gzBid →
      l.toNat ≤ len.toNat →
      (∃ sz, readNatField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz) →
      readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
      (∃ p, readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p ∧ 0 ≤ p ∧
        (l.toNat : Int) ≤ 2 ^ 63 - 1 - p) →
      readNatField? prog.tags m8 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a8 → a8 ≤ nb.toNat →
      (r.toInt = 0 → a8 = 0) → (r.toInt = 0 ∨ r.toInt = -1) →
      (∃ boff : Int64, bufPtr = .ptr bb boff ∧ 0 ≤ boff.toInt ∧ boff.toInt + (len.toNat : Int) < 2 ^ 63 ∧
        o' = Int64.ofInt (boff.toInt + ((len.toNat - l.toNat : Nat) : Int))) →
      readField? prog.tags m8 (.ptr gw.gzBid 136) "z_stream_s" "next_in" =
        some (.ptr bb (Int64.ofInt (o'.toInt + ((nb.toNat - a8 : Nat) : Int)))) →
      Readable m8 (.ptr bb o') l.toNat →
      DisjointFrom bufPtr (fun x => x ∈ gw8.ownedList ∨ x = os8.errnoBlk ∨ os8.strerrorBlk = some x) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := ("n", .int .u32 nb, .int .u32) :: gzwwRegs gw.gzBid bufPtr l len roomV (.int .i32 r), stack := [],
          mem := m8, os := os8 } (gzwwLargeBodyRest5 L)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
      { regs := ("n", .int .u32 nb, .int .u32) :: gzwwRegs gw.gzBid bufPtr l len roomV rt, stack := [], mem := mm,
        os := oss } (gzwwLargeBodyRest L) := by
  obtain ⟨_, hll, ⟨sz, hszm, hpos⟩, hskm, ⟨p, hpm, hp0, hroomL⟩, havm, ⟨bb, off, hbuf, hoffl, hoffh, hnim, hrdm⟩, hW⟩ := hP
  obtain ⟨gwH, hgH, FH, hdisH⟩ := hW gw6 hb6 (gzww_pre_of_post F6.1)
  have Fm := gzw_frozenStepPost_trans F6 FH
  have hinvH := FH.1.2.2.2.2.2.1
  have hgzb := hinvH.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := hinvH
  rw [hgH] at hpath_f hgzb
  have hzS : StructAt prog.tags mm gw.gzBid 136 zStreamSchema true FieldVals.empty := by
    have hS := gzState_to_structAt_empty h hgzb hpath_f
    have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
    have := gzState_strm_member hS (zStreamLayoutOK_of_init h); rw [h136] at this; exact this
  unfold gzwwLargeBodyRest5 gzwwLargeBody gzwwLargeList gzwwLarge at H5
  unfold gzwwLargeBodyRest gzwwLargeBody gzwwLargeList gzwwLarge
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at H5 ⊢
  simp only [hl1, Nat.zero_add, List.contains, List.elem, Bool.false_eq_true, ↓reduceIte, List.drop] at H5 ⊢
  -- state->strm.avail_in = n;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm_avail_in h rfl (by decide) ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := mm, os := oss }) hzS
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine gzww_vcCast_u32_u32 rfl ⟨vst_int _, fun m7 _ hz7 hmut7 => ?_⟩
  have hmut : MemMutRange mm m7 gwH.gzBid 144 148 := by
    have e : (Int64.toInt 136).toNat = 136 := by decide
    rw [hgH]; simp only [e] at hmut7; exact hmut7
  have hpreH := gzww_pre_of_post FH.1
  have hszH : readNatField? prog.tags mm (.ptr gwH.gzBid 0) "gz_state" "size" = some sz := by rw [hgH]; exact hszm
  obtain ⟨Fst, hG7, hX7, hS7⟩ := gzww_strm_store h (c' := false) (gzw_frozenStep_refl hpreH) hszH hpos hmut
    (by decide) (by decide) (fun hc => by cases hc)
  rw [hgH] at hG7 hX7 hS7
  have F67 := gzw_frozenStepPost_trans FH Fst
  have hpre7 := gzww_pre_of_post Fst.1
  have hsz7 : readNatField? prog.tags m7 (.ptr gwH.gzBid 0) "gz_state" "size" = some sz := by
    rw [hgH]; unfold readNatField? at hszm ⊢; rw [hG7 "size" _ (by gz_schema_field_tac) (by decide)]; exact hszm
  have hav7 : readNatField? prog.tags m7 (.ptr gwH.gzBid 136) "z_stream_s" "avail_in" = some nb.toNat := by
    rw [hgH]; unfold readNatField?
    rw [gzww_structAt_readField' hz7 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)]; rfl
  have hni7 : readField? prog.tags m7 (.ptr gwH.gzBid 136) "z_stream_s" "next_in" =
      some (.ptr bb (Int64.ofInt (off.toInt + ((len.toNat - l.toNat : Nat) : Int)))) := by
    rw [hgH, hS7 "next_in" _ (by gz_schema_field_tac) (Or.inl (by decide))]; exact hnim
  have hbbgz : bb ≠ gw.gzBid := fun e => hdisH bb (by rw [hbuf]; rfl) (Or.inl (by rw [e, ← hgH]; simp [GzWitness.ownedList]))
  have hrd7 : Readable m7 (.ptr bb (Int64.ofInt (off.toInt + ((len.toNat - l.toNat : Nat) : Int)))) l.toNat := by
    obtain ⟨b1, o1, blk1, he1, hb1, hin1, hby1⟩ := hrdm
    simp only [Val.ptr.injEq] at he1
    obtain ⟨rfl, rfl⟩ := he1
    exact ⟨_, _, blk1, rfl, by rw [hmut.2.1 _ (by rw [hgH]; exact hbbgz)]; exact hb1, hin1, hby1⟩
  -- ret = gz_comp(state, Z_NO_FLUSH);
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_comp ?_
  (try dsimp only [CTy.unqual]); rw [hctr]
  refine ⟨Cc.sym_eq, Cc.retTy_eq.symm, by rw [Cc.paramTys_eq], Cc.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, show Sem.ofIntCast IntKind.i32 0 = Val.int IntKind.i32 (BitVec.ofInt 32 0)
    from rfl]
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [GzwriteApi.gzwa_coerce_comp Cc gw.gzBid (BitVec.ofInt 32 0)]
  dsimp only
  rw [Cc.pre_eq]
  have hargs7 : ([.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 0)] : List Val) =
      [.ptr gwH.gzBid 0, .int .i32 (BitVec.ofInt 32 0)] := by rw [hgH]
  refine ⟨⟨gwH, BitVec.ofInt 32 0, hargs7, hpre7, by decide, by decide, Or.inr ⟨sz, _, nb.toNat, hsz7, hpos, hni7, hav7,
    Or.inr (gzww_readable_shrink hrd7 hnb), fun b hb hbad => ?_⟩⟩, fun rv m8 os8 hpo => ?_⟩
  · simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    refine hdisH bb (by rw [hbuf]; rfl) ?_
    rcases hbad with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inl (by rw [h1]; simp [GzWitness.ownedList])
    · exact Or.inl (by rw [h1]; simp [GzWitness.ownedList])
    · exact Or.inl (by simp [GzWitness.ownedList, h1])
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl (by simp [GzWitness.ownedList, h1])
    · exact Or.inl (by simp [GzWitness.ownedList, h1])
  rw [Cc.post_eq, hargs7] at hpo
  obtain ⟨gw8, hg8, _, _, S8⟩ := hpo.1.2 gwH _ rfl hpre7 sz hsz7 hpos
  obtain ⟨r, hr'⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
    obtain ⟨_, _, r, _, _, hrv, _⟩ := hpo.1.1.1.1; exact ⟨r, hrv⟩
  subst hr'
  obtain ⟨gwE, flE, r0, gwE', hargsE, hrv, hr, hposE, hfldE, _, _, hcaseE, PE⟩ := hpo.1.1.1.1
  cases hrv
  have hbE : gwE.gzBid = gwH.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsE; exact hargsE.1.symm
  have hflE : flE = BitVec.ofInt 32 0 := by
    simp only [List.cons.injEq, and_true] at hargsE
    obtain ⟨_, hf⟩ := hargsE; cases hf; rfl
  have hbE' : gwE'.gzBid = gw.gzBid := by rw [PE.2.2.2.1, hbE, hgH]
  have hb8 : gw8.gzBid = gw.gzBid := by rw [hg8, hgH]
  obtain ⟨_, hsz8, _, nI', aI', hni', hav', hle', heq', hlt', hz'⟩ :=
    hcaseE sz _ nb.toNat (by rw [hbE]; exact hsz7) hpos (by rw [hbE]; exact hni7) (by rw [hbE]; exact hav7)
  rw [hbE'] at hsz8 hni' hav'
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, ?_⟩
  refine vcCast_i32 ⟨vst_int _, vcBindVal_i32 fun r' hr'' => ?_⟩
  subst hr''
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, Bool.false_eq_true]
  have F68 := gzw_frozenStepPost_trans F67 S8
  have hdis7' : DisjointFrom (.ptr bb (Int64.ofInt (off.toInt + ((len.toNat - l.toNat : Nat) : Int))))
      (fun x => x ∈ gwH.ownedList ∨ x = oss.errnoBlk ∨ oss.strerrorBlk = some x) := fun b hb => by
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb; exact hdisH _ (by rw [hbuf]; rfl)
  obtain ⟨hrd8, hdis8⟩ := gzww_buf_frame S8.1 hrd7 hdis7'
  refine H5 m8 os8 gw8 _ aI' bb _ F68 hb8 hll ⟨sz, hsz8, hpos⟩ ?_ ?_ hav' hle' (fun h0 => hz' (by rw [hflE]; decide) h0)
    hr ⟨off, hbuf, hoffl, hoffh, rfl⟩ ?_ hrd8 (fun b hb => ?_)
  · have := hfldE "skip" (by simp)
    unfold readIntField? at hskm ⊢; rw [← hbE', this, hbE, hgH, hG7 "skip" _ (by gz_schema_field_tac) (by decide)]
    exact hskm
  · refine ⟨p, ?_, hp0, hroomL⟩
    rw [← hbE', hposE, hbE, hgH]; unfold readIntField? at hpm ⊢; rw [hX7 "pos" (Or.inr (Or.inr rfl))]; exact hpm
  · by_cases ha : aI' = nb.toNat
    · rw [hni', heq' ha, ha, Nat.sub_self]
      rw [show (((0 : Nat) : Int)) = 0 from rfl, Int.add_zero, Int64.ofInt_toInt]
    · obtain ⟨ib, ioff, hnI, hnI', _⟩ := hlt' (by omega)
      simp only [Val.ptr.injEq] at hnI
      obtain ⟨rfl, rfl⟩ := hnI
      rw [hni', hnI']
      have e : ((nb.toNat : Int) - (aI' : Int)) = ((nb.toNat - aI' : Nat) : Int) := by omega
      first | (rw [e]) | (simp only [e])
  · rw [hbuf] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    exact hdis8 _ rfl

end Zlib.Proof.GzwriteWr
