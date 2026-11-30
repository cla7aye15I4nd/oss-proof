import Zlib.Proof.Gzread.Look.CopyPre
import Zlib.Proof.Gzread.Look.Top.Top9
import Zlib.Proof.Gzread.Look.Drop6
import Zlib.Proof.Gzread.StrmLayout
import Zlib.Proof.Deflate.WinHelpers

/-! # `gz_look` raw copy: `GzLookCopyObl` from the copy chain; the `gz_room` overflow branch
(`gz_error(state, Z_DATA_ERROR, "requested length does not fit in int")`-style) stays a named
obligation (`Zlib.Proof.GzreadLookCopyVC`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Remaining obligation of the raw copy: `gz_room` returned less than `avail_in` (position overflow),
then `gz_error(state, -3, …)` and the tail. -/
def GzrLookCopyOvfObl (prog : Prog) (c2 : CallContract) (K : ContPost)
    (m : Mem) (os : OSState) (gw : GzWitness) (ob : BlockId) (a : Nat) : Prop :=
  ∀ m1 m2 m3 m4 (r : BitVec 32),
    MemMutRange m m1 gw.gzBid 8 16 →
    readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0) →
    MemMutRange m1 m2 ob 0 a →
    (∃ blk', m2.blocks ob = some blk' ∧ ∀ j < a, ∃ u : UInt8, blk'.bytes j = .byte u) →
    MemBlocksUnchanged m2 m3 →
    MemMutRange m3 m4 gw.gzBid 0 4 →
    readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "have" = some r.toNat → r.toNat < a →
    (∀ x, readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x → x + (r.toNat : Int) ≤ 2 ^ 63 - 1) →
    ∀ (hsz : gzLookOvfStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m4.nextBlock ≤ sb) (base : UInt64),
      c2.pre (allocAt m4 sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
        [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] ∧
      ∀ rv'' m'' os'', c2.post (allocAt m4 sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
          [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] rv'' m'' os'' →
        GzLookCopyTailObl prog K m'' os'' gw.gzBid

theorem gzr_toNat_ofNat32 {a : Nat} (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem gzr_toNat_ofNatU32 {a : Nat} (h : a < 2 ^ 32) : (BitVec.ofNat IntKind.u32.bits a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem gzr_readNat_of_structAt_u32 {tags : TypeEnv} {m : Mem} {gz : BlockId} {off : Int64} {schema : StructSchema}
    {st fld : String} {fd : FieldDesc} {vals : FieldVals} {w : BitVec 32}
    (hs : StructAt tags m gz off schema true vals) (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some (.int .u32 w)) :
    readNatField? tags m (.ptr gz off) st fld = some w.toNat := by
  unfold readNatField?; rw [gzL_structAt_readField? hs hty hf hv]; rfl

theorem gzr_lookCopyObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gw : GzWitness} {sz a : Nat}
    (hcm : ∀ c, contracts "memcpy" = some c →
      (∀ mm args, MemcpyPre mm os args → c.pre mm os args) ∧
      ∀ mm oo args rv m' os', c.post mm oo args rv m' os' → MemcpyPost mm oo args rv m' os')
    (hcr : ∀ c, contracts "gz_room" = some c →
      (∀ mm args, GzRoomPre prog gEnv m0 os0 mm os args → c.pre mm os args) ∧
      ∀ mm oo args rv m' os', c.post mm oo args rv m' os' → GzRoomPost prog mm oo args rv m' os')
    (hk : ∀ rv m6 os6, GzrLookAt prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m6 os6 → K.onReturn rv m6 os6)
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszF : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hhave0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hhow0 : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 0)
    (hai : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a) (ha0 : a ≠ 0)
    {ib : BlockId} {io : Int64}
    (hni : readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib io))
    (HOVF : ∀ c2 ob, contracts "gz_error" = some c2 → gw.out? = some ob →
      GzrLookCopyOvfObl prog c2 K m os gw ob a) :
    GzLookCopyObl prog contracts K m os gw.gzBid := by
  intro cm cr c2 hcm0 hcr0 hc20
  have hI := hstep.1.1
  have h136 : (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) = (136 : Int64) := by decide
  obtain ⟨ob, obk, ibk, o, hout, houtF, hobk, hobp, hobsz, hin, hibk, hio, hoa, hisz, hby⟩ :=
    gzr_copy_facts_of_inv hstep.2.1 hstep.2.2.1 hszF hpos hai ha0 hni
  subst hio
  have ha32 : a < 2 ^ 32 := readNatField?_u32_lt (zStreamLayoutOK_of_init hI) rfl (by gz_schema_field_tac) rfl hai
  have hsz32 : sz < 2 ^ 32 := readNatField?_u32_lt (gzStateLayoutOK_of_init hI) rfl (by gz_schema_field_tac) rfl hszF
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hnd := hstep.2.1.1
  have hgo : gw.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hgi : gw.gzBid ≠ ib := (gw_owned_other_ne hnd (b := ib) (by simp [hin])).2.1.symm
  have hio_ob : ib ≠ ob := gzr_ne_out_pre hnd hout (by simp [hin])
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 _ hgzmem).2
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := hstep.2.1.2.1
  obtain ⟨plen, _, _, hpath⟩ := hstep.2.1.2.2.1
  have hrw : HeapRwBlock m gw.gzBid 248 8 := ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩
  obtain ⟨fdo, hfo⟩ : ∃ fd, gzStateSchema.field? "out" = some fd := ⟨_, by gz_schema_field_tac⟩
  have hsat := (gzState_to_structAt_empty hI hrw hpath).withField hfo
    (readVal_of_readField?_schema (gzStateLayoutOK_of_init hI) rfl hfo houtF)
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hfs : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty :=
    HeapRwBlock.to_structAt_of_aligned hFL (hrw.mono (by decide) (by decide))
      (fun _ hb => isAligned_8_of_readField?_gz_path hI hb hpath)
  refine ⟨_, FieldVals.empty, ob, hsat, by simp [FieldVals.set], hfs, ?_⟩
  intro m1 hf1 hmm1
  have hRZ1 : ∀ fld, readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld =>
    gzr_rf_mut hmm1 hgzb hne rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136)
      (by decide) (by decide) (fun fd _ _ => Or.inl (by omega))
  have haiF : readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
      some (.int .u32 (BitVec.ofNat 32 a)) :=
    readField?_u32_of_readNat (zStreamLayoutOK_of_init hI) rfl (by gz_schema_field_tac) rfl hai
  have hnx1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0) :=
    gzL_structAt_readField? hf1 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  have hib1 : m1.blocks ib = some ibk := (hmm1.2.1 _ (Ne.symm hgi)).trans hibk
  have hob1 : m1.blocks ob = some obk := (hmm1.2.1 _ (Ne.symm hgo)).trans hobk
  have ho63 : (Int64.ofNat o).toInt = (o : Int) := gzAv_i64_ofNat_toInt (by omega)
  have hread : Readable m1 (.ptr ib (Int64.ofNat o)) a :=
    ⟨ib, _, ibk, rfl, hib1, inBounds_iff.mpr ⟨by rw [ho63]; omega, by rw [ho63]; simp; omega⟩,
      fun i hi => by rw [ho63]; simpa using hby i hi⟩
  have hwrit : Writable m1 (.ptr ob 0) a :=
    ⟨ob, 0, obk, rfl, hob1, hobp, inBounds_iff.mpr ⟨by decide, by simp; omega⟩⟩
  have hnA : (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 a)).toNat = a := by
    have e64 : IntKind.u64.bits = 64 := rfl
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, e64]
    rw [Nat.mod_eq_of_lt ha32, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨bytes, _, _, _, _, hrb, hblen, hbyt, hpre⟩ :=
    memcpy_pre_of_readable_writable (os := os) hread (Nat.le_refl _) hwrit hio_ob hnA
  refine ⟨ib, Int64.ofNat o, a, by rw [h136, hRZ1]; exact hni, by rw [h136, hRZ1]; exact haiF,
    (hcm cm hcm0).1 _ _ hpre, fun rv m2 os2 hpo => ?_⟩
  obtain ⟨hos2, hm2, blk2, hb2, hby2⟩ := gzr_memcpy_mut ((hcm cm hcm0).2 _ _ _ _ _ _ hpo) hob1 hrb
  erw [hnA] at hm2 hby2
  subst hos2
  have e2 : m2.blocks gw.gzBid = m1.blocks gw.gzBid := hm2.2.1 _ hgo
  have hai2 : readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) := by
    rw [readField?_congr_block prog.tags e2, hRZ1]; exact haiF
  have hst2 := gzr_stepPre_copyHead hstep hszF hpos hout hhave0 hhow0 hmm1 hnx1 hm2
  refine ⟨by rw [h136]; exact hai2, (hcr cr hcr0).1 _ _ ⟨gw, BitVec.ofNat 32 a, rfl, hst2, ?_⟩,
    fun rv' m3 os3 hpo' => ?_⟩
  · show (BitVec.ofNat 32 a).toNat ≥ 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha32]; omega
  obtain ⟨hm3, hos3, ⟨mx, r, hmx, hrv, hrle⟩, hbnd⟩ := (hcr cr hcr0).2 _ _ _ _ _ _ hpo'
  simp only [List.tail_cons, List.cons.injEq, and_true] at hmx
  injection hmx with _ hmx
  subst hos3; subst hrv
  have hmxA : mx.toNat = a := by rw [← hmx]; exact gzr_toNat_ofNat32 ha32
  have hrle' : r.toNat ≤ a := by omega
  have e3 : m3.blocks gw.gzBid = m1.blocks gw.gzBid := (hm3.2 _).trans e2
  -- heap block and `path` along the remaining steps
  have hrwM : ∀ {mA mB : Mem} {lo hi : Nat}, HeapRwBlock mA gw.gzBid 248 8 → MemMutRange mA mB gw.gzBid lo hi →
      HeapRwBlock mB gw.gzBid 248 8 := fun ⟨g, hg, hk', hp', hs', ha'⟩ hmut => by
    obtain ⟨g', hg', hmeta, _⟩ := hmut.2.2 g hg
    exact ⟨g', hg', hmeta.2.2.2.1.trans hk', hmeta.2.2.1.trans hp', hmeta.1.symm ▸ hs', hmeta.2.1.symm ▸ ha'⟩
  have hpathM : ∀ {mA mB : Mem} {lo hi : Nat} {g : Block}, MemMutRange mA mB gw.gzBid lo hi →
      mA.blocks gw.gzBid = some g → (40 ≤ lo ∨ hi ≤ 32) →
      readField? prog.tags mA (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) →
      readField? prog.tags mB (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) :=
    fun hmut hg hlo hp => by
      rw [gzr_rf_mut hmut hg hne rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0)
        (by decide) (by decide) (fun fd hmem hname => ?_)]
      · exact hp
      · have hall : gzStateSchema.fields.all (fun f => f.name != "path" || decide (f.off = 32 ∧ f.sz = 8)) = true := by
          decide
        have := List.all_eq_true.mp hall fd hmem
        rw [hname] at this
        simp at this
        omega
  obtain ⟨g1, hg1, _, _⟩ := hmm1.2.2 gzb hgzb
  have hrw1 := hrwM hrw hmm1
  have hpath1 := hpathM hmm1 hgzb (Or.inr (by omega)) hpath
  have hrw3 : HeapRwBlock m3 gw.gzBid 248 8 := hrw1.congr_blocks e3
  have hpath3 : readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
    rw [readField?_congr_block prog.tags e3]; exact hpath1
  have hb3 : m3.blocks gw.gzBid = some g1 := e3.trans hg1
  have hfs3 : StructAt prog.tags m3 gw.gzBid 0 gzFileSchema true FieldVals.empty :=
    HeapRwBlock.to_structAt_of_aligned hFL (hrw3.mono (by decide) (by decide))
      (fun _ hb => isAligned_8_of_readField?_gz_path hI hb hpath3)
  refine ⟨r, FieldVals.empty, rfl, hfs3, fun m4 hf4 hmm4 => ?_⟩
  have hhv4 : readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "have" = some r.toNat :=
    gzr_readNat_of_structAt_u32 hf4 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  obtain ⟨g4, hg4, _, _⟩ := hmm4.2.2 g1 hb3
  have hRZ4 : ∀ fld, readField? prog.tags m4 (.ptr gw.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld => by
    rw [gzr_rf_mut hmm4 hb3 hne rfl (zStreamSchemaComplete_of_init hI) (zStreamLayoutOK_of_init hI) (base := 136)
      (by decide) (by decide) (fun fd _ _ => Or.inl (by omega)), readField?_congr_block prog.tags e3, hRZ1]
  have hbyA : ∃ blk', m2.blocks ob = some blk' ∧ ∀ j < a, ∃ u : UInt8, blk'.bytes j = .byte u := by
    refine ⟨blk2, hb2, fun j hj => ?_⟩
    obtain ⟨u, hu⟩ := hbyt j hj
    exact ⟨u, by rw [hby2 j hj, hu]; rfl⟩
  refine ⟨by rw [h136, hRZ4]; exact haiF, fun hlt hsz sb hle base => HOVF c2 ob hc20 hout m1 m2 m3 m4 r hmm1 hnx1 hm2
    hbyA hm3 hmm4 hhv4 (by simpa only [gzr_toNat_ofNat32 ha32, gzr_toNat_ofNatU32 ha32] using hlt)
    (fun x hx => hbnd gw.gzBid r x rfl rfl hx) hsz sb hle base, fun hnl => ?_⟩
  have hra : r.toNat = a := by
    refine Nat.le_antisymm hrle' (Nat.not_lt.mp fun h => hnl ?_)
    first | rw [gzr_toNat_ofNat32 ha32] | rw [gzr_toNat_ofNatU32 ha32]
    exact h
  have hrw4 := hrwM hrw3 hmm4
  have hpath4 := hpathM hmm4 hb3 (Or.inr (by omega)) hpath3
  have hs4 := gzState_to_structAt_empty hI hrw4 hpath4
  refine ⟨FieldVals.empty, by rw [h136]; exact gzStrm_structAt hI hs4, fun m5 hz5 hmm5 => ?_⟩
  rw [h136] at hz5
  have hai5 : readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 :=
    gzr_readNat_of_structAt_u32 (w := BitVec.ofInt 32 0) hz5 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  have hrw5 := hrwM hrw4 hmm5
  have hpath5 := hpathM hmm5 hg4 (Or.inl (by omega)) hpath4
  refine ⟨FieldVals.empty, gzState_to_structAt_empty hI hrw5 hpath5, fun m6 hs6 hmm6 => ?_⟩
  have hhow6 : readIntField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "how" = some 1 := by
    unfold readIntField?
    rw [gzL_structAt_readField? (v := .int .i32 (BitVec.ofInt 32 1)) hs6 rfl (by gz_schema_field_tac)
      (by simp [FieldVals.set])]; rfl
  have hob2 : ∃ blk', m2.blocks ob = some blk' ∧ ∀ j < r.toNat, ∃ u : UInt8, blk'.bytes j = .byte u := by
    refine ⟨blk2, hb2, fun j hj => ?_⟩
    obtain ⟨u, hu⟩ := hbyt j (by omega)
    exact ⟨u, by rw [hby2 j (by omega), hu]; rfl⟩
  have hpos3 : ∀ x, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x := fun x hx => by
    refine readIntField?_of_field_eq ?_ hx
    rw [readField?_congr_block prog.tags e3, gzr_rf_mut hmm1 hgzb hne rfl
      (hI.base.prog_tags_eq ▸ gzFileSchemaComplete) hFL (base := 0) (by decide) (by decide) (fun fd hmem hname => ?_)]
    have hall : gzFileSchema.fields.all (fun f => f.name != "pos" || decide (16 ≤ f.off)) = true := by decide
    have := List.all_eq_true.mp hall fd hmem
    rw [hname] at this; simp at this; omega
  exact hk _ _ _ (gzr_lookAt_copy_noerr hstep hszF hpos hout hhave0 hmm1 hnx1 hm2 hob2 hm3 hmm4 hhv4 hmm5 hai5 hmm6
    hhow6 (by omega) (fun x hx => hbnd gw.gzBid r x rfl rfl (hpos3 x hx)))

end Zlib.Proof.Gzread
