import Zlib.Proof.Gzread.Fetch.CopyAux
import Zlib.Proof.Gzread.Fetch.Arms
import Zlib.Proof.Gzread.StepTrans
import Zlib.Proof.Gzread.Load.Spec
import Zlib.Proof.Gzread.Look.InitOk

/-! # `gz_fetch`, `COPY` arm: discharged against `gz_room` and the coherent `gz_load` post
(`Zlib.Proof.GzreadFetchCopy2`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrRoomLen_toNat (rr : BitVec 32) :
    1 ≤ (gzrRoomLen rr).toNat ∧ ((gzrRoomLen rr).toNat = rr.toNat ∨ (rr.toNat = 0 ∧ (gzrRoomLen rr).toNat = 1)) := by
  unfold gzrRoomLen
  by_cases h0 : rr = 0
  · subst h0; simp
  · simp only [h0]
    have : rr.toNat ≠ 0 := fun h' => h0 (BitVec.eq_of_toNat_eq (by simpa using h'))
    exact ⟨by simp; omega, Or.inl rfl⟩

theorem gzr_tight_arith {xPos : Int} {rr hv len : Nat} (hb1 : xPos + (rr : Int) ≤ 2 ^ 63 - 1) (hle : hv ≤ len)
    (hlen : len = rr ∨ (rr = 0 ∧ len = 1)) (hlt : xPos < 2 ^ 63 - 1) : xPos + (hv : Int) ≤ 2 ^ 63 - 1 := by
  omega

theorem gzr_fetchArm_copy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hproj : ∀ s0 n s, inv s0 n s → gzrFetchInvS prog gEnv m0 os0 s0 n s)
    (hbud : strict = true → os.readBudget.isSome = true)
    (hsR : ∃ c, contracts "gz_room" = some c)
    (hcR : ∀ c, contracts "gz_room" = some c → c.sym = "gz_room" ∧ c.retTy = .int .u32 ∧
      c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty) ∧ c.variadic = false ∧
      (∀ mm oo args, (strict = true → oo.readBudget.isSome = true) → GzRoomPre prog gEnv m0 os0 mm oo args →
        c.pre mm oo args) ∧
      (∀ mm oo args rv m' os', c.post mm oo args rv m' os' → GzRoomPost prog mm oo args rv m' os'))
    (hsD : ∃ c, contracts "gz_load" = some c)
    (hcD : ∀ c, contracts "gz_load" = some c → c.sym = "gz_load" ∧ c.retTy = .int .i32 ∧
      c.paramTys = gzreadTU_fn_gz_load.params.map (·.ty) ∧ c.variadic = false ∧
      (∀ mm oo args, (strict = true → oo.readBudget.isSome = true) → GzLoadPre prog gEnv m0 os0 mm oo args →
        c.pre mm oo args) ∧
      (∀ mm oo args rv m' os', c.post mm oo args rv m' os' → FrozenGzLoadPostCoh prog gEnv m0 os0 mm oo args rv m' os')) :
    GzrFetchArmVC prog gEnv m0 os0 strict contracts inv 1 5 m os gw := by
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
  obtain ⟨sz, ob, obk, hszF, hpos, hsz31, hout, houtF, hobk, hobkk, hobp, hobs, hai0, _⟩ :=
    gzr_copy_state_facts S1.2.1 S1.2.2.1 hhow (by decide)
  have hai1 := hai0 rfl
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := S1.2.1.2.1
  obtain ⟨plen, _, _, hpath⟩ := S1.2.1.2.2.1
  have hrw : HeapRwBlock m1 gw1.gzBid 248 8 := ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩
  have hsz32 : sz < 2 ^ 32 := by omega
  obtain ⟨_, hrds⟩ := readVal_u32_of_readNatField?_schema (gzStateLayoutOK_of_init hI) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hszF
  have hsat := ((gzState_to_structAt_empty hI hrw hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hrds).withField
    (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (readVal_of_readField?_schema (gzStateLayoutOK_of_init hI) rfl
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) houtF)
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hfs : StructAt prog.tags m1 gw1.gzBid 0 gzFileSchema true FieldVals.empty :=
    HeapRwBlock.to_structAt_of_aligned hFL (hrw.mono (by decide) (by decide))
      (fun _ hb => isAligned_8_of_readField?_gz_path hI hb hpath)
  obtain ⟨cr, hcr⟩ := hsR
  obtain ⟨hsymr, hretr, hptr, hvar, hprer, hpostr⟩ := hcR cr hcr
  obtain ⟨cl, hcl⟩ := hsD
  obtain ⟨hsyml, hretl, hptl, hval, hprel, hpostl⟩ := hcD cl hcl
  have hbud1 : strict = true → os1.readBudget.isSome = true := fun hs => I.2.2.2.2.2.1 (hbud hs)
  rw [← hg1]
  refine gzr_fetch_copyArm (ob := ob) h hcr hsymr hretr hptr hvar hcl hsyml hretl hptl hval hsat (by simp [FieldVals.set]; rfl)
    (by simp [FieldVals.set]) hfs
    (hprer _ _ _ hbud1 ⟨gw1, _, rfl, S1, by show ((BitVec.ofNat 32 sz) <<< (1:Nat)).toNat ≥ 1; rw [gzr_shl1_toNat hsz31]; omega⟩) (fun rv m2 os2 hpo => ?_)
  obtain ⟨⟨hnb, hbl⟩, hos2, ⟨mx, rr, hmx, hrv, hrle⟩, hbnd⟩ := hpostr _ _ _ _ _ _ hpo
  simp only [List.tail_cons, List.cons.injEq, and_true] at hmx
  injection hmx with _ hmx
  subst os2; subst hrv
  have hmx' : mx.toNat = 2 * sz := by
    rw [← hmx]; show ((BitVec.ofNat 32 sz) <<< (1:Nat)).toNat = 2 * sz; exact gzr_shl1_toNat hsz31
  have hrr : rr.toNat ≤ 2 * sz := by omega
  refine ⟨rr, rfl, hbl, fun m3 hfs3 hmm3 => ?_⟩
  have hm13 : MemMutRange m1 m3 gw1.gzBid 8 16 :=
    ⟨Nat.le_trans hnb hmm3.1, fun x hx => (hmm3.2.1 x hx).trans (hbl x), fun blk hb => hmm3.2.2 blk ((hbl _).trans hb)⟩
  have hgzmem : gw1.gzBid ∈ gw1.ownedList := by simp [GzWitness.ownedList]
  have hnd := S1.2.1.1
  have hne : gw1.gzBid ≠ os1.errnoBlk := by rw [S1.1.2.2.errnoBlkEq]; exact (S1.2.2.2.1 _ hgzmem).2
  have hRS : ∀ {schema : StructSchema} {st : String} {off : Int64} {base : Nat} {fld : String},
      schema.ty = .structTy st → StructSchemaComplete prog.tags schema → StructLayoutOK prog.tags schema →
      off.toInt = base → base + schema.size < 2 ^ 62 →
      (∀ fd ∈ schema.fields, fd.name = fld → 16 ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ 8) →
      readField? prog.tags m3 (.ptr gw1.gzBid off) st fld = readField? prog.tags m1 (.ptr gw1.gzBid off) st fld :=
    fun hty hc hok hoff hsm hd => gzr_rf_mut hm13 hgzb hne hty hc hok hoff hsm hd
  have hGall : gzStateSchema.fields.all (fun f => f.name == "x" || decide (16 ≤ f.off)) = true := by decide
  have hG3 : ∀ fld, fld ≠ "x" → readField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" fld := fun fld h1 =>
    hRS rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide) (by decide)
      (fun fd hmem hname => by
        have := List.all_eq_true.mp hGall fd hmem
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        rcases this with e | e
        · exact absurd (hname.symm.trans e) h1
        · exact Or.inl (by omega))
  have hZ3 : ∀ fld, readField? prog.tags m3 (.ptr gw1.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" fld := fun fld =>
    hRS rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136) (by decide) (by decide)
      (fun fd _ _ => Or.inl (by omega))
  have hFC := hI.base.prog_tags_eq ▸ gzFileSchemaComplete
  have hFall : gzFileSchema.fields.all (fun f => f.name == "next" || decide (16 ≤ f.off ∨ f.off + f.sz ≤ 8)) = true := by
    decide
  have hF3 : ∀ fld, fld ≠ "next" → readField? prog.tags m3 (.ptr gw1.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" fld := fun fld h1 =>
    hRS rfl hFC hFL (base := 0) (by decide) (by decide) (fun fd hmem hname => by
      have := List.all_eq_true.mp hFall fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with e | e
      · exact absurd (hname.symm.trans e) h1
      · omega)
  have hnx3 : readField? prog.tags m3 (.ptr gw1.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0) :=
    gzL_structAt_readField? hfs3 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  have hhow3 := readIntField?_of_field_eq (hG3 "how" (by decide)) hhow
  have hai3 := readNatField?_of_field_eq (hZ3 "avail_in") hai1
  have hszF3 := readNatField?_of_field_eq (hG3 "size" (by decide)) hszF
  have st3 := gzr_stepPre_copyHeadG S1 hszF hpos hout hhave1A (Or.inr ⟨hhow, hai1⟩) hm13 hnx3
    (MemMutRange.refl m3 ob 0 0)
  -- facts for `GzLoadPre`
  have hob3 : m3.blocks ob = some obk := by
    have hgo : ob ≠ gw1.gzBid := Ne.symm (gzr_ne_out_pre hnd hout (by simp))
    rw [hm13.2.1 _ hgo, hobk]
  have hpa_ne : gw1.pathBid ≠ gw1.gzBid := by
    intro he; simp only [GzWitness.ownedList] at hnd; rw [he] at hnd
    exact (List.nodup_cons.mp hnd).1 (by simp)
  have hlen0 := gzrRoomLen_toNat rr
  have hrrw : @BitVec.toNat 32 rr = @BitVec.toNat IntKind.u32.bits rr := rfl
  have hlw : @BitVec.toNat IntKind.u32.bits (gzrRoomLen rr) = @BitVec.toNat 32 (gzrRoomLen rr) := rfl
  have hlen1 : (gzrRoomLen rr).toNat ≤ 2 * sz := by omega
  obtain ⟨gzb3, hgzb3, hgzk3, hgzp3, hgzs3, hgza3⟩ := st3.2.1.2.1
  obtain ⟨plen3, _, _, hpath3⟩ := st3.2.1.2.2.1
  have hob_ne : ∀ b, PtrBlock (Val.ptr ob 0) = some b → b = ob := fun b hb => by simp [PtrBlock] at hb; exact hb.symm
  have hobO : ob ∈ gw1.ownedList := by simp [GzWitness.ownedList, hout]
  have hpos3 : ∀ x, readIntField? prog.tags m3 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some x →
      readIntField? prog.tags m2 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some x := fun x hx => by
    rw [readIntField?_congr_block prog.tags (hbl _)]
    exact readIntField?_of_field_eq (hF3 "pos" (by decide)).symm hx
  refine ⟨hprel _ _ _ hbud1 ⟨gw1, .ptr ob 0, gzrRoomLen rr, .ptr gw1.gzBid 0, gw1.gzBid, 0, rfl, st3, rfl,
    gzr_typedCell_have hI ⟨gzb3, hgzb3, hgzk3, hgzp3, hgzs3, hgza3⟩ hpath3, Ne.symm hpa_ne, ?_, hne, ?_, ?_, ?_, ?_,
    fun _ => rfl, ⟨ob, 0, obk, rfl, hob3, hobp, by rw [inBounds_iff]; simp; omega⟩, ?_,
    fun _ => ⟨sz, ob, hszF3, hout, rfl, hlen1, hnx3⟩, ?_, fun _ x hx => ?_, fun _ _ _ => hai3,
    ⟨sz, hszF3, hpos⟩⟩, fun rv' m4 os4 hpo' => ?_⟩
  · intro mb hm he; subst he
    simp only [GzWitness.ownedList, hm] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
  · intro b hb he; subst he
    exact (S1.2.2.2.2.1 _ hb).1 hgzmem
  · intro b hb he
    exact (gw_owned_other_ne hnd (b := b) (by simp only [List.mem_append]; exact Or.inr hb)).2.1 he.symm
  · intro b hb he
    exact (gw_owned_other_ne hnd (b := b) (by simp [hb])).2.1 he.symm
  · intro b hb he; subst he
    rw [hout] at hb; injection hb with hb
    exact gzr_ne_out_pre hnd hout (b := gw1.gzBid) (by simp) hb.symm
  · intro b hb hS
    have e := hob_ne b hb; subst e
    rcases hS with h1 | h1 | h1 | h1 | h1 | h1
    · exact gzr_ne_out_pre hnd hout (by simp) h1.symm
    · exact gzr_ne_out_pre hnd hout (by simp) h1.symm
    · exact gzr_ne_out_pre hnd hout (by simp [h1]) rfl
    · exact gzr_ne_out_stream hnd hout h1 rfl
    · exact (by rw [S1.1.2.2.errnoBlkEq] at h1; exact (S1.2.2.2.1 _ hobO).2 h1)
    · exact (S1.2.2.2.2.1 _ h1).1 hobO
  · intro b hb he; subst he
    exact gzr_ne_out_pre hnd hout (b := gw1.gzBid) (by simp) (hob_ne _ hb)
  · have hx1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some x :=
      readIntField?_of_field_eq (hF3 "pos" (by decide)).symm hx
    have hb0 := gzr_b8_of_inv (r := 0) S1.2.1 hhave1A x hx1
    have hb1 := hbnd gw1.gzBid rr x rfl rfl (hpos3 x hx)
    refine ⟨by omega, ?_⟩
    omega
  · -- the `gz_load` post
    have hpoF := hpostl _ _ _ _ _ _ hpo'
    obtain ⟨⟨⟨gwL, bufL, lenL, hpL, hbL, hoffL, rl, have', gwL', hargsL, hhpL, hretL, hr01, hhrd, hle', _, _, _, _, _,
      _, _, hz0, _, hbudL, hfldL, hzfL, hbudL2, hstepL⟩, hExtra, _⟩, hCoh⟩ := hpoF
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
    obtain ⟨hgL, rfl, hlenL, rfl⟩ := hargsL
    injection hhpL with e1 e2
    subst e1; subst e2
    injection hlenL with _ hlenL
    subst hlenL
    obtain ⟨gwc, gw4, bpc, lenc, hbc, hoffc, hargsc, hstc, P, _, _, _, _⟩ := hCoh
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsc
    obtain ⟨hgc, rfl, hlc, ⟨ec1, ec2⟩⟩ := hargsc
    subst ec1; subst ec2
    injection hlc with _ hlc
    subst hlc
    have ec : gwc = gw1 := GzStateInvBase.gzr_witness_unique hstc.2.1 st3.2.1 hgc.symm (by rw [← hgc]; exact st3.2.2.1)
    subst ec
    have P' := gzr_frozenStep_shrinkExtra (fun b hb => by
      rcases hb with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd rfl h1
      · have e := hob_ne b h2; subst e
        refine ⟨Or.inl hobO, fun blk hb' => ?_⟩
        rw [hob3] at hb'; cases hb'; rw [hobkk]; decide) P
    have E13 := (OSLocalEffect.refl_mr m1 os1 [(gwc.gzBid, 8, 16)]).step_range_mem (lo := 8) (hi := 16) hm13
      (by rw [hgzb]; rfl) (by simp) (Nat.le_refl _) (Nat.le_refl _)
    have F13 := frozenGzReadStepPost_of_gzOnly S1 E13 (fun r hr => by simp at hr; rw [hr]) st3.2.1 st3.2.2.1
      st3.2.2.2.2.2
    have hown1 : ∀ b ∈ gwc.ownedList, (m1.blocks b).isSome = true := fun b hb => by
      obtain ⟨blk, h1, _⟩ := S1.2.1.owned_heap b hb; rw [h1]; rfl
    have hown0 : ∀ b ∈ gwE.ownedList, (m.blocks b).isSome = true := fun b hb => by
      obtain ⟨blk, h1, _⟩ := hstE.2.1.owned_heap b hb; rw [h1]; rfl
    have F04 := frozenGzReadStepPost_trans hown0 I.2.1 (frozenGzReadStepPost_trans hown1 F13 P')
    have S4 := gzr_stepPre_of_post P'.1
    have hg4 : gw4.gzBid = gwc.gzBid := P'.1.2.2.1
    have hgL' : gwL'.gzBid = gwc.gzBid := hstepL.2.2.1.trans hgL.symm
    have hposE := (hExtra gwc.gzBid _ _ gwc.gzBid 0 rfl).1 "pos" (by simp)
    have hpos4 : readIntField? prog.tags m4 (.ptr gw4.gzBid 0) "gzFile_s" "pos" =
        readIntField? prog.tags m (.ptr gwE.gzBid 0) "gzFile_s" "pos" := by
      rw [hg4, ← I.2.2.1]
      unfold readIntField?; rw [hposE, hF3 "pos" (by decide)]
    have hskip4 : readIntField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "skip" =
        readIntField? prog.tags m (.ptr gwE.gzBid 0) "gz_state" "skip" := by
      rw [← I.2.2.2.1]
      have e := hfldL "skip" (by simp)
      rw [hgL', ← hgL] at e
      unfold readIntField?; rw [hg4, e, hG3 "skip" (by decide)]
    have hsize4 : readNatField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "size" =
        readNatField? prog.tags m1 (.ptr gwc.gzBid 0) "gz_state" "size" := by
      have e := hfldL "size" (by simp)
      rw [hgL', ← hgL] at e
      unfold readNatField?; rw [hg4, e, hG3 "size" (by decide)]
    have I4 : GzrFetchInv prog gEnv m0 os0 m os gwE m4 os4 gw4 :=
      ⟨S4, F04, hpos4, hskip4, fun rb hrb => by
        obtain ⟨rb1, e1, e2⟩ := I.2.2.2.2.1 rb hrb
        obtain ⟨rb2, e3, e4⟩ := hbudL rb1 e1
        exact ⟨rb2, e3, by omega⟩, fun hb => hbudL2 (I.2.2.2.2.2.1 hb),
        (I.2.2.2.2.2.2).imp (fun e => hsize4.trans e) id⟩
    have hFLh : fieldLayout? prog.tags (.structTy "gzFile_s") "have" = some (0, .int .u32) := by
      rw [hI.base.prog_tags_eq]; exact fieldLayout_gzFile_s_have
    have hhave4 : readNatField? prog.tags m4 (.ptr gw4.gzBid 0) "gzFile_s" "have" = some have'.toNat := by
      rw [hg4]; exact gzAv_readNat_of_readVal_u32 hFLh hhrd
    have hinvT : ∀ xPos, readIntField? prog.tags m (.ptr gwE.gzBid 0) "gzFile_s" "pos" = some xPos →
        xPos < 2 ^ 63 - 1 → GzStateInv prog.tags gEnv m4 gw4 := by
      intro xPos hx hlt
      have hx2 : readIntField? prog.tags m2 (.ptr gwc.gzBid 0) "gzFile_s" "pos" = some xPos := by
        rw [readIntField?_congr_block prog.tags (hbl _), I.2.2.1]; exact hx
      have hb1 := hbnd gwc.gzBid rr xPos rfl rfl hx2
      refine gzr_inv_tight_of_bound S4.2.1 (by rw [hpos4]; exact hx) hhave4
        (gzr_tight_arith (rr := rr.toNat) (len := (gzrRoomLen rr).toNat) hb1 hle' ?_ hlt)
      rcases hlen0.2 with h' | ⟨h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h1, h2⟩
    refine ⟨rl, hretL, fun hr => ?_, fun hr => ?_⟩
    · show FrozenGzFetchPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0] _ m4 os4
      have hrl : rl = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (hr.trans (by decide))
      subst hrl
      rw [← hgE]
      exact gzr_fetchPostCoh_of_inv hstE I4 (Or.inr (by decide)) hinvT (fun _ hr0 => absurd hr0 (by decide))
    · show FrozenGzFetchPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0] _ m4 os4
      have hr0 : rl.toInt = 0 := by rcases hr01 with h1 | h1; exact h1; exact absurd h1 hr
      rw [← hgE]
      refine gzr_fetchPostCoh_of_inv hstE I4 (Or.inl (by decide)) hinvT (fun _ _ h2 => Or.inl ?_)
      rw [hhave4] at h2
      have hz : have'.toNat = 0 := by injection h2
      obtain ⟨⟨eof', he1, he2⟩, _⟩ := hz0 hr0 hz
      refine ⟨⟨eof', by rw [hg4, ← hgL']; exact he1, he2⟩, ?_⟩
      have e := hzfL "avail_in" (by simp)
      rw [hgL', ← hgL] at e
      rw [hg4]; exact readNatField?_of_field_eq e.symm.symm hai3


end Zlib.Proof.Gzread
