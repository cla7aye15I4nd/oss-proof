import Zlib.Proof.Gzread.Fetch.Gzip1
import Zlib.Proof.Gzread.Fetch.Copy2
import Zlib.Proof.Gzread.Fetch.Look2

/-! # `gz_fetch`, `GZIP` arm: discharged against `gz_room` and the coherent `gz_decomp` post, up to the
two named steps `GzrStrmOutFrame` and `GzrDecompStepUp` (`Zlib.Proof.GzreadFetchGzip2`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Back edge where `X` is needed only when the loop condition holds. -/
theorem gzr_fetch_backedgeC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (_h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {s0 : SymState} {n : Nat} {m : Mem} {os : OSState} {gw gw2 : GzWitness} {room : Val} {m2 : Mem} {os2 : OSState}
    (hstep0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrFetchInv prog gEnv m0 os0 m os gw m2 os2 gw2) (hgz : gw2.gzBid = gw.gzBid)
    (hinvT : ∀ xPos, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
      xPos < 2 ^ 63 - 1 → GzStateInv prog.tags gEnv m2 gw2)
    (HX : readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 →
      (∀ eof, readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "eof" = some eof → eof ≠ 0 →
        readNatField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 → False) →
      if strict then meas { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 } < n ∧
          inv s0 (meas { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 })
            { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 }
        else inv s0 0 { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 }) :
    (gzrFetchLoopK strict prog contracts gEnv inv meas
      (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
      s0 n).normal { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 } := by
  have hI := hstep0.1.1
  have S2 := I.1
  have hmd2 := S2.2.2.1
  rw [hgz] at hmd2
  obtain ⟨⟨hv, hhv⟩, ⟨eof, heof⟩, ⟨a, hai⟩⟩ := gzr_fetch_m2facts S2.2.1 S2.2.2.1
  rw [hgz] at hhv heof hai
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := S2.2.1.2.1
  obtain ⟨plen, _, _, hpath⟩ := S2.2.1.2.2.1
  rw [hgz] at hgzb hpath
  have hrw : HeapRwBlock m2 gw.gzBid 248 8 := ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hfs0 : StructAt prog.tags m2 gw.gzBid 0 gzFileSchema true FieldVals.empty :=
    HeapRwBlock.to_structAt_of_aligned hFL (hrw.mono (by decide) (by decide))
      (fun _ hb => isAligned_8_of_readField?_gz_path hI hb hpath)
  obtain ⟨hhv32, hrdv⟩ := readVal_u32_of_readNatField?_schema hFL rfl
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) rfl hhv
  have hfs := hfs0.withField (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) hrdv
  obtain ⟨he1, he2, hrde⟩ := readVal_i32_of_readIntField?_schema (gzStateLayoutOK_of_init hI) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) rfl heof
  have hsat := (gzState_to_structAt_empty hI hrw hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) hrde
  have ha32 : a < 2 ^ 32 := readNatField?_u32_lt (zStreamLayoutOK_of_init hI) rfl (by gz_schema_field_tac) rfl hai
  have h136 : Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)) = 136 := by decide
  have hav : readField? prog.tags m2 (.ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) := by
    rw [h136]; exact readField?_u32_of_readNat (zStreamLayoutOK_of_init hI) rfl (by gz_schema_field_tac) rfl hai
  show vcExprR _ _ _ _ _ _ _ _ _
  refine vcExprR_mono (fun v _ s3 _ _ ⟨hv', hs3⟩ => ?_)
    (gzr_fetchCond_pure (contracts := contracts) (os := os2) (room := room) hI hfs (by simp [FieldVals.set]; rfl) hhv32
      hsat (by simp [FieldVals.set]) he1 he2 hav ha32)
  subst hv' hs3
  by_cases hP : (decide (hv = 0) && (decide (eof = 0) || decide (a ≠ 0))) = true
  · rw [hP]
    refine vcBranch_int_ne_zero (by decide) ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨hc1, hc2⟩ := hP
    subst hc1
    refine HX hhv (fun eof' he' hne' ha' => ?_)
    rw [heof] at he'; cases he'
    rw [hai] at ha'; cases ha'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc2
    rcases hc2 with h1 | h1
    · exact hne' h1
    · exact h1 rfl
  · rw [Bool.eq_false_iff.mpr hP]
    refine vcBranch_int_eq_zero (by decide) ?_
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_i32 ?_
    simp only [SymState.exitFn_of_stack_nil]
    refine gzr_fetchPostCoh_of_inv hstep0 I (Or.inl (by decide)) hinvT (fun _ _ h2 => Or.inl ?_)
    rw [hgz] at h2
    rw [hhv] at h2; cases h2
    simp only [decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hP
    obtain ⟨hP1, hP2⟩ := hP
    have hP2' : a = 0 := Classical.byContradiction hP2
    subst hP2'
    rw [hgz]
    exact ⟨⟨eof, heof, hP1⟩, hai⟩


/-- Narrowed step 1: the step precondition survives the `strm->avail_out` / `strm->next_out` stores
(bytes `160..172` of the `gz_state` block) of the `GZIP` arm. -/
def GzrStrmOutFrame (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m m' os (gw : GzWitness), GzReadStepPre prog gEnv m0 os0 m os gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 2 →
    MemMutRange m m' gw.gzBid 160 172 → GzReadStepPre prog gEnv m0 os0 m' os gw

/-- Narrowed step 2 (the `U` of `gzr_fetchInv_decomp`, with the `GzDecompPost` facts available): after
`gz_decomp` with `next_out = state->out`, drop the `next_out` extra block and upgrade `checkReadX`. -/
def GzrDecompStepUp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m1 os1 (gw1 : GzWitness) r (gw2 : GzWitness) m2 os2 ob sz, GzReadStepPre prog gEnv m0 os0 m1 os1 gw1 →
    gw1.out? = some ob → readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz →
    readField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob 0) →
    (∀ a, readNatField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "avail_out" = some a → a ≤ 2 * sz) →
    GzrDecompPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2 →
    FrozenGzReadStepPostCore false prog gEnv m0 os0 m1 os1 gw1 (fun b => PtrBlock (.ptr ob 0) = some b) m2 os2 gw2 →
    FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os2 gw2 ∧
      GzReadStepPre prog gEnv m0 os0 m2 os2 gw2

theorem gzr_stream_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {hw : Int}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hh : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "how" = some hw) (hw0 : hw ≠ 0) :
    ∃ iw, gw.stream? = some (.inl iw) := by
  rcases h with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmr, _, _, hread, _⟩
  rw [hmd] at f1; cases f1
  obtain ⟨_, how, _, _, _, hh', _, _, _, _, j0, _⟩ := hmr rfl
  rw [hh] at hh'; cases hh'
  rcases Nat.eq_zero_or_pos size with h0 | h0
  · exact absurd (j0 h0) hw0
  · obtain ⟨_, _, _, iw0, _, _, _, _, hst0, _⟩ := hread ⟨h0, rfl⟩
    exact ⟨iw0, hst0⟩

theorem gzr_fetchArm_gzip {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hproj : ∀ s0 n s, inv s0 n s → gzrFetchInvS prog gEnv m0 os0 s0 n s)
    (hXg : ∀ n (S : SymState),
      gzrFetchInvS prog gEnv m0 os0 { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } 0 S →
      (strict = true → gzrFetchMeasS prog.tags S < n) →
      if strict then gzrFetchMeasS prog.tags S < n ∧
          inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } (gzrFetchMeasS prog.tags S) S
        else inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } 0 S)
    (hng : ∀ n s1, inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n s1 →
      strict = true → gzrFetchMeasS prog.tags s1 ≤ n)
    (hbud : strict = true → os.readBudget.isSome = true)
    (hsR : ∃ c, contracts "gz_room" = some c)
    (hcR : ∀ c, contracts "gz_room" = some c → c.sym = "gz_room" ∧ c.retTy = .int .u32 ∧
      c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty) ∧ c.variadic = false ∧
      (∀ mm oo args, (strict = true → oo.readBudget.isSome = true) → GzRoomPre prog gEnv m0 os0 mm oo args →
        c.pre mm oo args) ∧
      (∀ mm oo args rv m' os', c.post mm oo args rv m' os' → GzRoomPost prog mm oo args rv m' os'))
    (hsD : ∃ c, contracts "gz_decomp" = some c)
    (hcD : ∀ c, contracts "gz_decomp" = some c → c.sym = "gz_decomp" ∧ c.retTy = .int .i32 ∧
      c.paramTys = gzreadTU_fn_gz_decomp.params.map (·.ty) ∧ c.variadic = false ∧
      (∀ mm oo args, (strict = true → oo.readBudget.isSome = true) → GzDecompPre prog gEnv m0 os0 mm oo args →
        c.pre mm oo args) ∧
      (∀ mm oo args rv m' os', c.post mm oo args rv m' os' → FrozenGzDecompPostCoh prog gEnv m0 os0 mm oo args rv m' os'))
    (HFr : GzrStrmOutFrame prog gEnv m0 os0) (HU : GzrDecompStepUp prog gEnv m0 os0) :
    GzrFetchArmVC prog gEnv m0 os0 strict contracts inv 2 10 m os gw := by
  intro n room m1 os1 gwE gw1 hn hgE hstE I hg1 hhow
  have hinv : inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n
      { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 } := by
    cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢ <;> first | exact hn | (rw [hn.1]; exact hn.2)
  obtain ⟨gwA, _, _, hrA, _, _, _, _, _, hhaveA, _, hhave1A⟩ := hproj _ _ _ hinv
  have hgA : gwA.gzBid = gw.gzBid := by
    have := congrArg (fun r : RegEnv => r.lookup "state") hrA
    simp [RegEnv.lookup] at this
    exact this.symm
  dsimp only at hhaveA hhave1A
  rw [hgA] at hhaveA hhave1A
  have hI := hstE.1.1
  have S1 := I.1
  rw [← hg1] at hhow hhave1A
  obtain ⟨sz, ob, obk, hszF, hpos, hsz31, hout, houtF, hobk, hobkk, hobp, hobs, _, _⟩ :=
    gzr_copy_state_facts S1.2.1 S1.2.2.1 hhow (by decide)
  have hsz8 := gzr_size_ge8 S1.2.1 hszF hpos
  obtain ⟨iw, hiw⟩ := gzr_stream_of_inv S1.2.1 S1.2.2.1 hhow (by decide)
  have hzs1 := gzr_zstate_of_inv S1.2.1 S1.2.2.1 hhow (by decide) hiw
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := S1.2.1.2.1
  obtain ⟨plen, _, _, hpath⟩ := S1.2.1.2.2.1
  have hrw : HeapRwBlock m1 gw1.gzBid 248 8 := ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩
  obtain ⟨_, hrds⟩ := readVal_u32_of_readNatField?_schema (gzStateLayoutOK_of_init hI) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hszF
  have hsat := ((gzState_to_structAt_empty hI hrw hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hrds).withField
    (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (readVal_of_readField?_schema (gzStateLayoutOK_of_init hI) rfl
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) houtF)
  have h136 : Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)) = 136 := by decide
  have hz : StructAt prog.tags m1 gw1.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) zStreamSchema true
      FieldVals.empty := by
    rw [h136]; exact gzStrm_structAt h (gzState_to_structAt_empty hI hrw hpath)
  obtain ⟨cr, hcr⟩ := hsR
  obtain ⟨hsymr, hretr, hptr, hvar, hprer, hpostr⟩ := hcR cr hcr
  obtain ⟨cd, hcd⟩ := hsD
  obtain ⟨hsymd, hretd, hptd, hvad, hpred, hpostd⟩ := hcD cd hcd
  have hbud1 : strict = true → os1.readBudget.isSome = true := fun hs => I.2.2.2.2.2.1 (hbud hs)
  rw [← hg1]
  refine gzr_fetch_gzipArm (ob := ob) h hcr hsymr hretr hptr hvar hcd hsymd hretd hptd hvad hsat
    (by simp [FieldVals.set]; rfl) (by simp [FieldVals.set]) hz
    (hprer _ _ _ hbud1 ⟨gw1, _, rfl, S1, by show ((BitVec.ofNat 32 sz) <<< (1:Nat)).toNat ≥ 1; rw [gzr_shl1_toNat hsz31]; omega⟩)
    (fun rv m2 os2 hpo => ?_)
  obtain ⟨⟨hnb, hbl⟩, hos2, ⟨mx, rr, hmx, hrv, hrle⟩, hbnd⟩ := hpostr _ _ _ _ _ _ hpo
  simp only [List.tail_cons, List.cons.injEq, and_true] at hmx
  injection hmx with _ hmx
  subst os2; subst hrv
  have hmx' : mx.toNat = 2 * sz := by
    rw [← hmx]; show ((BitVec.ofNat 32 sz) <<< (1:Nat)).toNat = 2 * sz; exact gzr_shl1_toNat hsz31
  have hrr : rr.toNat ≤ 2 * sz := by omega
  refine ⟨rr, rfl, hbl, fun m3 hz3 hmm3 m4 hz4 hmm4 => ?_⟩
  have hm13 : MemMutRange m1 m3 gw1.gzBid 168 172 :=
    ⟨Nat.le_trans hnb hmm3.1, fun x hx => (hmm3.2.1 x hx).trans (hbl x), fun blk hb => hmm3.2.2 blk ((hbl _).trans hb)⟩
  have hm14 : MemMutRange m1 m4 gw1.gzBid 160 172 :=
    gzL_memMut_trans hm13 hmm4 (by decide) (by decide) (by decide) (by decide)
  have S4 := HFr _ _ _ _ S1 hhow hm14
  have hgzmem : gw1.gzBid ∈ gw1.ownedList := by simp [GzWitness.ownedList]
  have hnd := S1.2.1.1
  have hne : gw1.gzBid ≠ os1.errnoBlk := by rw [S1.1.2.2.errnoBlkEq]; exact (S1.2.2.2.1 _ hgzmem).2
  have hRS : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 →
      (∀ fd ∈ schema.fields, fd.name = fld → 172 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 160) →
      readField? prog.tags m4 (.ptr gw1.gzBid off) st fld = readField? prog.tags m1 (.ptr gw1.gzBid off) st fld :=
    fun hty hc hok hoff hsm hd => gzr_rf_mut hm14 hgzb hne hty hc hok hoff hsm hd
  have hGall : gzStateSchema.fields.all (fun f => f.name == "strm" || decide (f.off + f.sz ≤ 160)) = true := by decide
  have hG4 : ∀ fld, fld ≠ "strm" → readField? prog.tags m4 (.ptr gw1.gzBid 0) "gz_state" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" fld := fun fld h1 =>
    hRS rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd hmem hname => by
        have := List.all_eq_true.mp hGall fd hmem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rcases this with e | e
        · exact absurd (hname.symm.trans e) h1
        · exact Or.inr (by omega))
  have hZall : zStreamSchema.fields.all (fun f => f.name == "next_out" || f.name == "avail_out" ||
      decide (172 ≤ 136 + f.off ∨ 136 + f.off + f.sz ≤ 160)) = true := by decide
  have hZ4 : ∀ fld, fld ≠ "next_out" → fld ≠ "avail_out" → readField? prog.tags m4 (.ptr gw1.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" fld := fun fld h1 h2 =>
    hRS rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136) (by decide) (by decide)
      (fun fd hmem hname => by
        have := List.all_eq_true.mp hZall fd hmem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rcases this with (e | e) | e
        · exact absurd (hname.symm.trans e) h1
        · exact absurd (hname.symm.trans e) h2
        · exact e)
  have hFC := hI.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hFall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 160)) = true := by decide
  have hF4 : ∀ fld, readField? prog.tags m4 (.ptr gw1.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" fld := fun fld =>
    hRS rfl hFC hFL (base := 0) (by decide) (by decide) (fun fd hmem _ => by
      have := List.all_eq_true.mp hFall fd hmem
      simp only [decide_eq_true_eq] at this
      omega)
  have hhow4 := readIntField?_of_field_eq (hG4 "how" (by decide)) hhow
  have hszF4 := readNatField?_of_field_eq (hG4 "size" (by decide)) hszF
  have hhave4 := readNatField?_of_field_eq (hF4 "have") hhave1A
  rw [h136] at hz4
  have hno4 : readField? prog.tags m4 (.ptr gw1.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob 0) :=
    gzL_structAt_readField? hz4 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  have hao4v : readField? prog.tags m4 (.ptr gw1.gzBid 136) "z_stream_s" "avail_out" =
      some (.int .u32 (gzrRoomLen rr)) :=
    gzL_structAt_readField? hz4 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  have hao4 : readNatField? prog.tags m4 (.ptr gw1.gzBid 136) "z_stream_s" "avail_out" =
      some (gzrRoomLen rr).toNat := by
    simp [readNatField?, hao4v, IntKind.signed]; rfl
  have hlen0 := gzrRoomLen_toNat rr
  have hrrw : @BitVec.toNat 32 rr = @BitVec.toNat IntKind.u32.bits rr := rfl
  have hlw : @BitVec.toNat IntKind.u32.bits (gzrRoomLen rr) = @BitVec.toNat 32 (gzrRoomLen rr) := rfl
  have hlen1 : (gzrRoomLen rr).toNat ≤ 2 * sz := by omega
  have hgo : ob ≠ gw1.gzBid := Ne.symm (gzr_ne_out_pre hnd hout (by simp))
  have hob4 : m4.blocks ob = some obk := by rw [hm14.2.1 _ hgo, hobk]
  have hobO : ob ∈ gw1.ownedList := by simp [GzWitness.ownedList, hout]
  refine ⟨hpred _ _ _ hbud1 ⟨gw1, sz, (gzrRoomLen rr).toNat, .ptr ob 0, rfl, S4, hszF4, hsz8, hhow4, hno4, hao4,
    by omega, ⟨ob, 0, obk, rfl, hob4, hobp, by rw [inBounds_iff]; simp; omega⟩, ?_, hhave4, fun x hx => ?_⟩,
    fun rv' m5 os5 hpo' => ?_⟩
  · intro b hb hS
    have e : b = ob := by simp [PtrBlock] at hb; exact hb.symm
    subst e
    rcases hS with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact hgo h1
    · exact gzr_ne_out_pre hnd hout (by simp) h1.symm
    · exact gzr_ne_out_pre hnd hout (by simp [h1]) rfl
    · exact (by rw [S1.1.2.2.errnoBlkEq] at h1; exact (S1.2.2.2.1 _ hobO).2 h1)
    · exact (S1.2.2.2.2.1 _ h1).1 hobO
    · exact gzr_ne_out_pre hnd hout (by simp [h1]) rfl
    · exact gzr_ne_out_stream hnd hout h1 rfl
  · have hx1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some x :=
      readIntField?_of_field_eq (hF4 "pos").symm hx
    have hx2 : readIntField? prog.tags m2 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some x := by
      rw [readIntField?_congr_block prog.tags (hbl _)]; exact hx1
    have hb1 := hbnd gw1.gzBid rr x rfl rfl hx2
    omega
  · -- the `gz_decomp` post
    obtain ⟨r, gw5, nextOut, hrv', W, hno', F⟩ := hpostd _ _ _ _ _ _ hpo' gw1 rfl S4
    rw [hno4] at hno'; cases hno'
    obtain ⟨F45, S5⟩ := HU _ _ _ _ _ _ _ ob sz S4 hout hszF4 hno4
      (fun a ha => by rw [hao4] at ha; cases ha; exact hlen1) W F
    obtain ⟨no, ao, xh, ao', hr01, hno5, hao5, hhv5, _, hle5, hxh5, _, _, _, hpos5, hskip5, _, _, hsz5, hdec5, hbudW,
      hbudW2, _⟩ := W
    rw [hao4] at hao5; cases hao5
    have hg5 : gw5.gzBid = gw1.gzBid := F45.1.2.2.1
    have E14 := (OSLocalEffect.refl_mr m1 os1 [(gw1.gzBid, 160, 172)]).step_range_mem (lo := 160) (hi := 172) hm14
      (by rw [hgzb]; rfl) (by simp) (Nat.le_refl _) (Nat.le_refl _)
    have F14 := frozenGzReadStepPost_of_gzOnly S1 E14 (fun r hr => by simp at hr; rw [hr]) S4.2.1 S4.2.2.1
      S4.2.2.2.2.2
    have hown1 : ∀ b ∈ gw1.ownedList, (m1.blocks b).isSome = true := fun b hb => by
      obtain ⟨blk, h1, _⟩ := S1.2.1.owned_heap b hb; rw [h1]; rfl
    have hown0 : ∀ b ∈ gwE.ownedList, (m.blocks b).isSome = true := fun b hb => by
      obtain ⟨blk, h1, _⟩ := hstE.2.1.owned_heap b hb; rw [h1]; rfl
    have F05 := frozenGzReadStepPost_trans hown0 I.2.1 (frozenGzReadStepPost_trans hown1 F14 F45)
    have hpos5' : readIntField? prog.tags m5 (.ptr gw5.gzBid 0) "gzFile_s" "pos" =
        readIntField? prog.tags m (.ptr gwE.gzBid 0) "gzFile_s" "pos" := by
      rw [hpos5, ← I.2.2.1]; unfold readIntField?; rw [hF4 "pos"]
    have hskip5' : readIntField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "skip" =
        readIntField? prog.tags m (.ptr gwE.gzBid 0) "gz_state" "skip" := by
      rw [hskip5, ← I.2.2.2.1]; unfold readIntField?; rw [hG4 "skip" (by decide)]
    have hsize5 : readNatField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "size" =
        readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" := by
      rw [hsz5]; unfold readNatField?; rw [hG4 "size" (by decide)]
    have I5 : GzrFetchInv prog gEnv m0 os0 m os gwE m5 os5 gw5 :=
      ⟨S5, F05, hpos5', hskip5', fun rb hrb => by
        obtain ⟨rb1, e1, e2⟩ := I.2.2.2.2.1 rb hrb
        obtain ⟨rb2, e3, e4⟩ := hbudW rb1 e1
        exact ⟨rb2, e3, by omega⟩, fun hb => hbudW2 (I.2.2.2.2.2.1 hb),
        (I.2.2.2.2.2.2).imp (fun e => hsize5.trans e) id⟩
    have hinvT : ∀ xPos, readIntField? prog.tags m (.ptr gwE.gzBid 0) "gzFile_s" "pos" = some xPos →
        xPos < 2 ^ 63 - 1 → GzStateInv prog.tags gEnv m5 gw5 := by
      intro xPos hx hlt
      have hx1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some xPos := by
        rw [I.2.2.1]; exact hx
      have hx2 : readIntField? prog.tags m2 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some xPos := by
        rw [readIntField?_congr_block prog.tags (hbl _)]; exact hx1
      have hb1 := hbnd gw1.gzBid rr xPos rfl rfl hx2
      refine gzr_inv_tight_of_bound S5.2.1 (by rw [hpos5']; exact hx) hhv5
        (gzr_tight_arith (rr := rr.toNat) (len := (gzrRoomLen rr).toNat) hb1 (by omega) ?_ hlt)
      rcases hlen0.2 with h' | ⟨h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h1, h2⟩
    refine ⟨r, hrv', fun hr => ?_, fun hr => ?_⟩
    · show FrozenGzFetchPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0] _ m5 os5
      have hrl : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (hr.trans (by decide))
      subst hrl
      rw [← hgE]
      exact gzr_fetchPostCoh_of_inv hstE I5 (Or.inr (by decide)) hinvT (fun _ hr0 => absurd hr0 (by decide))
    · have hr0 : r.toInt = 0 := by rcases hr01 with h1 | h1; exact h1; exact absurd h1 hr
      rw [hg1]
      show (gzrFetchLoopK strict prog contracts gEnv inv (gzrFetchMeasS prog.tags)
          (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
          { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n).normal
        { regs := gzrFetchRegs gw.gzBid (.int .u32 rr), stack := [], mem := m5, os := os5 }
      rw [← hgE]
      have hg5E : gw5.gzBid = gwE.gzBid := hg5.trans (hg1.trans hgE.symm)
      refine gzr_fetch_backedgeC h hstE I5 hg5E hinvT (fun hhv hcond => ?_)
      rw [hgE] at hhv hcond ⊢
      refine hXg n _ ⟨gwE, gw5, .int .u32 rr, by rw [hgE], rfl, by rw [hgE], rfl, hg5E, hstE,
        by rw [hgE]; exact hhaveA, I5, by rw [hgE]; exact hhv⟩ (fun hs => ?_)
      have hle := hng n _ hinv hs
      refine Nat.lt_of_lt_of_le ?_ hle
      have hgw5 : gw5.gzBid = gw.gzBid := hg5.trans hg1
      have hxh0 : xh = 0 := by
        rw [hgw5, hhv] at hhv5; injection hhv5 with e; exact e.symm
      rcases hdec5 hr0 hxh0 with ⟨⟨eof', he1, he2⟩, ha0⟩ | ⟨hhow5, hprog⟩
      · rw [hgw5] at he1 ha0; exact (hcond eof' he1 he2 ha0).elim
      · rw [hg5] at hhow5 hprog
        obtain ⟨rb1, hrb1⟩ := Option.isSome_iff_exists.mp (hbud1 hs)
        obtain ⟨rb', hrb', hpr⟩ := hprog rb1 hrb1
        obtain ⟨_, _, ⟨a1, ha1⟩⟩ := gzr_fetch_m2facts S1.2.1 S1.2.2.1
        obtain ⟨_, _, ⟨a5, ha5⟩⟩ := gzr_fetch_m2facts S5.2.1 S5.2.2.1
        rw [hg5] at ha5
        have ha532 : a5 < 2 ^ 32 :=
          readNatField?_u32_lt (zStreamLayoutOK_of_init hI) rfl (by gz_schema_field_tac) rfl ha5
        have ha4 : readNatField? prog.tags m4 (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some a1 :=
          readNatField?_of_field_eq (hZ4 "avail_in" (by decide) (by decide)) ha1
        have hstne : iw.stBid ≠ gw1.gzBid :=
          (gw_owned_other_ne hnd (b := iw.stBid) (by simp [hiw, GzWitness.streamOwnedList, InflateWitness.ownedList])).2.1
        have hst4 : m4.blocks iw.stBid = m1.blocks iw.stBid := hm14.2.1 _ hstne
        have hph : (gzrFetchPhase prog.tags m1 gw1.gzBid = 0 ∧ ∃ iw', gw1.stream? = some (.inl iw') ∧
            readNatField? prog.tags m4 (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
            readNatField? prog.tags m4 (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0) ∨
            gzrFetchPhase prog.tags m1 gw1.gzBid = 2 := by
          by_cases hc : readNatField? prog.tags m1 (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 ∧
              readNatField? prog.tags m1 (.ptr iw.stBid 0) "inflate_state" "bits" = some 0
          · refine Or.inl ⟨gzr_phase_gzip0 hhow hzs1 hc.1 hc.2, iw, hiw, ?_, ?_⟩
            · rw [readNatField?_congr_block prog.tags hst4]; exact hc.1
            · rw [readNatField?_congr_block prog.tags hst4]; exact hc.2
          · refine Or.inr ?_
            unfold gzrFetchPhase; rw [hhow]; simp only [hzs1]; rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
        unfold gzrFetchMeasS
        rw [gzr_fetchGz_regs, gzr_fetchGz_regs, ← hg1, hrb1, hrb', ha1, ha5, gzr_phase_look hhow5]
        dsimp only [Option.getD]
        rcases hph with ⟨hp0, hdr⟩ | hp2
        · rw [hp0]
          refine gzFetchMeas_gzip_look (Or.inl rfl) ha532 ?_
          rcases hpr with h' | ⟨e, hh⟩
          · exact Or.inl h'
          · obtain ⟨x1, x2⟩ := hh a1 a5 ha4 ha5
            exact Or.inr ⟨e, x1, fun _ => x2 hdr⟩
        · rw [hp2]
          refine gzFetchMeas_gzip_look (Or.inr rfl) ha532 ?_
          rcases hpr with h' | ⟨e, hh⟩
          · exact Or.inl h'
          · obtain ⟨x1, _⟩ := hh a1 a5 ha4 ha5
            exact Or.inr ⟨e, x1, fun h => absurd h (by decide)⟩

end Zlib.Proof.Gzread
