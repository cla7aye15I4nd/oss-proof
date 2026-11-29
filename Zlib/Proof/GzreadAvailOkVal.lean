import Zlib.Proof.GzreadAvailSpecD

/-! # `gz_avail` success path: the value clauses of `GzAvailPost(0)` (`Zlib.Proof.GzreadAvailOkVal`)

`GzAvailOkRest` reduced to `GzAvailOkInv`: the `gz_state` invariant at the final memory after
`strm->avail_in = have + got; strm->next_in = state->in;`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The invariant at the memory after both `strm` stores. -/
def GzAvailOkInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ bid inBid A sz mm r m' os' (hv : BitVec 32) m4 m5 (gw2 gw2' : GzWitness) (extra : BlockSet),
    GzAvailCopied prog m bid inBid A mm →
    readField? prog.tags m (.ptr gz 0) "gz_state" "in" = some (.ptr inBid 0) →
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some A →
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz →
    readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some 0 →
    FrozenGzLoadPostCoh prog gEnv m0 os0 mm os (gzAvailLoadArgs gz inBid A sz bid) (.int .i32 r) m' os' → r.toInt ≠ -1 →
    Sem.readVal prog.tags m' bid 0 (.int .u32) = some (.int .u32 hv) →
    gw2.gzBid = gz → FrozenGzReadStepPost prog gEnv m0 os0 mm os gw2 extra m' os' gw2' →
    gw2'.in? = gw2.in? → gw2'.out? = gw2.out? → gw2'.stream? = gw2.stream? →
    (∀ ob, gw2.out? = some ob → ob ≠ inBid → m'.blocks ob = mm.blocks ob) →
    Sem.writeVal m' gz gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32))
      (.int .u32 (BitVec.ofNat 32 A + hv)) = some m4 →
    Sem.writeVal m4 gz gzAvailOffN gzAvailNextInTy (.ptr inBid 0) = some m5 →
    MemMutRange m' m5 gz 136 148 →
    StructAt prog.tags m5 gz 136 zStreamSchema true
      ((FieldVals.empty.set "avail_in" (.int .u32 (BitVec.ofNat 32 A + hv))).set "next_in" (.ptr inBid 0)) →
    GzStateInvCore true true prog.tags gEnv m5 gw2'

theorem gzAv_bv_add_toNat {A : Nat} {hv : BitVec 32} (h : A + hv.toNat < 2 ^ 32) :
    (BitVec.ofNat 32 A + hv).toNat = A + hv.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show A < 2 ^ 32 by omega)]
  exact Nat.mod_eq_of_lt h

theorem gzAv_readNat_of_readVal_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {st fld : String}
    {foff : Nat} {fty : CTy} {w : BitVec 32}
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (hr : Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty = some (.int .u32 w)) :
    readNatField? tags m (.ptr b off) st fld = some w.toNat := by
  have hf : readField? tags m (.ptr b off) st fld = some (.int .u32 w) := by
    simp only [readField?, hfl, bind, Option.bind]; exact hr
  simp [readNatField?, hf, IntKind.signed]; rfl

theorem gzAvailOkRest_of_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gz : BlockId} (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0])
    (HI : GzAvailOkInv prog gEnv m0 os0 m os gz) : GzAvailOkRest prog gEnv m0 os0 m os gz := by
  intro bid inBid A sz mm r m' os' hv m4 m5 gw2 gw2' extra hcop hin0 hav0 hszA heofA hpo hr hgot hgz2 P hin2 hout2 hstr2
    hobk hw4 hw5 hmutT hz5
  refine ⟨HI bid inBid A sz mm r m' os' hv m4 m5 gw2 gw2' extra hcop hin0 hav0 hszA heofA hpo hr hgot hgz2 P hin2 hout2 hstr2
    hobk hw4 hw5 hmutT hz5, fun T => ?_⟩
  obtain ⟨⟨gw1, bufPtr, len, havePtr, hb, hoff, r1, have', gw1', hargs, hhp, hret1, hr01, hrd, hle', _, _, _, _, _, _,
    _, heof0, hgt0, hbudle, hflds, hsflds, hbudS, hstepP⟩, hextra, _⟩ := hpo.1
  subst hhp
  simp only [gzAvailLoadArgs, List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hgz1, -, hlenEq, ⟨rfl, rfl⟩⟩ := hargs
  cases hlenEq
  cases hret1
  obtain ⟨gw, sz0, hargs0, hstep, hszf, hszpos, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs0
  subst hargs0
  have hss : sz0 = sz := by rw [hszf] at hszA; cases hszA; rfl
  subst hss
  have hhv : hv = have' := by rw [hgot] at hrd; cases hrd; rfl
  subst hhv
  have hr0 : r.toInt = 0 := by rcases hr01 with h1 | h1; exact h1; exact absurd h1 hr
  -- block facts
  have hcop0 := hcop
  obtain ⟨hle, base, hba, hmut, _⟩ := hcop0
  have hin : gw.in? = some inBid := gzAv_in_of_inv hstep.2.1 hszf hszpos hstep.2.2.1 hin0
  obtain ⟨_, hing, _⟩ := gw_owned_other_ne hstep.2.1.1 (b := inBid) (by simp [hin])
  have hgzb : (m.blocks gw.gzBid).isSome = true := by
    obtain ⟨b0, hb0, _⟩ := hstep.2.1.2.1; simp [hb0]
  have hgzne : gw.gzBid ≠ bid := fun he => by rw [he, m.fresh bid hle] at hgzb; cases hgzb
  have hgzmm : mm.blocks gw.gzBid = m.blocks gw.gzBid :=
    (hmut.2.1 _ (Ne.symm hing)).trans (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hgzne)
  have hbid1' : gw1'.gzBid = gw.gzBid := hstepP.2.2.1.trans hgz1.symm
  have hb2' : gw2'.gzBid = gw.gzBid := P.1.2.2.1.trans hgz2
  obtain ⟨gblk, hgb', _, _⟩ := P.1.2.2.2.2.1.owned_heap gw2'.gzBid (by simp [GzWitness.ownedList])
  rw [hb2'] at hgb'
  have hne' : gw.gzBid ≠ os'.errnoBlk := by
    rw [hstepP.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 gw.gzBid (by simp [GzWitness.ownedList])).2
  have E : OSLocalEffect m' m5 os' os' [(gw.gzBid, 136, 148)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl m' os').mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmutT (by simp [hgb']) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hfs : ∀ x, x ≠ bid → (m5.freeStack [bid]).blocks x = m5.blocks x := fun x hx => by
    simp [Mem.freeStack, hx]
  have hF : ∀ fld, fld ∈ (["mode", "size", "want", "fd", "direct", "junk", "how", "start",
        "past", "level", "strategy", "reset", "skip", "in", "out", "path"] : List String) →
      readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld hf
    have := hflds fld hf; rw [hbid1', ← hgz1] at this; rw [this, readField?_congr_block prog.tags hgzmm]
  -- `A ≤ size` and the sum bound
  have hok_g := gzStateLayoutOK_of_init h
  have hsz32 : sz0 < 2 ^ 32 := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hszf
  rcases hstep.2.1 with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hszf] at f3; cases f3
  have hm7 : mode = 7247 := by rw [hstep.2.2.1] at f1; cases f1; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨nextIn, availIn, _, hai, hcl⟩, _⟩ := hread ⟨hszpos, hm7⟩
  rw [hav0] at hai; cases hai
  have hAsz : A ≤ sz0 := by
    rcases hcl with ⟨h0, _⟩ | ⟨o, _, h2, _⟩
    · omega
    · omega
  have hlen := gzAvail_bvsub_toNat hAsz hsz32
  have hle2 : hv.toNat ≤ sz0 - A := by have h2 := hle'; erw [hlen] at h2; exact h2
  have hval := gzAv_bv_add_toNat (A := A) (hv := hv) (by omega)
  have hfl_av : fieldLayout? prog.tags (.structTy "z_stream_s") "avail_in" = some (8, .typedef "uInt" (.int .u32)) := by
    obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    rw [← hnm]; exact (zStreamLayoutOK_of_init h).fieldLayoutSome _ hmem
  have hav5 : readNatField? prog.tags m5 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
      some (BitVec.ofNat 32 A + hv).toNat :=
    gzAv_readNat_of_readVal_u32 hfl_av
      (hz5.readField (v := .int .u32 (BitVec.ofNat 32 A + hv))
        (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (by simp [FieldVals.set]))
  have hav5' : readNatField? prog.tags (m5.freeStack [bid]) (.ptr gw2'.gzBid 136) "z_stream_s" "avail_in" =
      some (A + hv.toNat) := by
    rw [hb2', readNatField?_congr_block prog.tags (hfs _ hgzne), hav5, hval]
  have heofP : ∀ e, readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "eof" = some e →
      readIntField? prog.tags (m5.freeStack [bid]) (.ptr gw2'.gzBid 0) "gz_state" "eof" = some e := by
    intro e he
    rw [hb2']; unfold readIntField? at he ⊢
    rw [readField?_congr_block prog.tags (hfs _ hgzne), readField?_gz_of_osLocalEffect h E hgb' hne' id (fun _ => rfl)
      (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)]
    exact he
  have hszm' := readNatField?_of_field_eq (hF "size" (by simp)) hszf
  have hinm' := (hF "in" (by simp)).trans hin0
  have hinv2' := P.1.2.2.2.2.1
  have hin2' : gw2'.in? = some inBid :=
    gzAv_in_of_inv hinv2' (by rw [hb2']; exact hszm') hszpos P.1.2.2.2.2.2.1 (by rw [hb2']; exact hinm')
  refine ⟨⟨gw2, BitVec.ofInt 32 0, gw2', by rw [hgz2], rfl, Or.inl (by decide), hin2, hout2, hstr2,
    fun ob hob => ?_, fun fld hf => ?_, fun fld hf => ?_, fun fld hf => ?_, fun h1 => absurd h1 (by decide),
    fun _ a0 a' ha0 ha' => ?_, hbudle, hbudS, T⟩, ?eofc⟩
  · have hob' : gw2'.out? = some ob := by rw [hout2]; exact hob
    have hne : inBid ≠ ob := gzAv_in_ne_out hinv2'.1 hin2' hob'
    have h1 := hobk ob hob (Ne.symm hne)
    have hobne : ob ≠ bid := fun he => by
      subst he
      obtain ⟨blk, hblk, hk, _⟩ := hinv2'.owned_heap ob (by simp [GzWitness.ownedList, hob'])
      rw [h1, (hmut.2.1 _ (fun he => hne he.symm)).trans (allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _)] at hblk
      cases hblk; cases hk
    have hobgz : ob ≠ gw.gzBid := by
      rw [← hb2']; exact (gw_owned_other_ne hinv2'.1 (b := ob) (by simp [hob'])).2.1
    have e1 : mm.blocks ob = m.blocks ob :=
      (hmut.2.1 ob (Ne.symm hne)).trans (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hobne)
    rw [hfs ob hobne, hmutT.2.1 ob hobgz, h1, e1]
  · have hGz : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
        readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld :=
      fun fld fd hf hle => readField?_gz_of_osLocalEffect h E hgb' hne' id (fun _ => rfl) hf
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
    rw [hb2', hgz2, readField?_congr_block prog.tags (hfs _ hgzne), ← hF fld hf]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact hGz _ _ (by gz_schema_field_tac) (by decide)
  · rw [hb2', hgz2, readField?_congr_block prog.tags (hfs _ hgzne)]
    obtain ⟨hnp, hhave, _⟩ := hextra _ _ _ _ _ rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [readField?_eq_of_osLocalEffect_ranges E hgb' hne' id (fun _ => rfl)
        (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_have) (by decide)
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; rw [sizeofTy_int]; decide),
        hhave (Ne.symm hgzne), readField?_congr_block prog.tags hgzmm]
    · rw [readField?_eq_of_osLocalEffect_ranges E hgb' hne' id (fun _ => rfl)
        (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_next) (by decide)
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; rw [sizeofTy_ptr]; decide),
        hnp "next" (by simp), readField?_congr_block prog.tags hgzmm]
    · rw [readField?_eq_of_osLocalEffect_ranges E hgb' hne' id (fun _ => rfl)
        (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_pos) (by decide)
        (fun r hr _ => by
          simp only [List.mem_singleton] at hr; subst hr; dsimp only; right
          rw [← sizeofTy_unqual]; change 16 + sizeofTy _ (.int .i64) ≤ 136; rw [sizeofTy_int]; decide),
        hnp "pos" (by simp), readField?_congr_block prog.tags hgzmm]
  · rw [hb2', hgz2, readField?_congr_block prog.tags (hfs _ hgzne)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · have hq := hsflds "next_out" (by simp)
      rw [hbid1', ← hgz1] at hq
      rw [← readField?_congr_block prog.tags hgzmm, ← hq]
      exact readField?_strm_of_osLocalEffect h E hgb' hne' id (fun _ => rfl)
        (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _)
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
    · have hq := hsflds "avail_out" (by simp)
      rw [hbid1', ← hgz1] at hq
      rw [← readField?_congr_block prog.tags hgzmm, ← hq]
      exact readField?_strm_of_osLocalEffect h E hgb' hne' id (fun _ => rfl)
        (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  · have e1 : a0 = A := by rw [hgz2, hav0] at ha0; exact (Option.some.inj ha0).symm
    have e2 : a' = A + hv.toNat := by rw [hav5'] at ha'; exact (Option.some.inj ha').symm
    subst e1 e2
    refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => hgt0 hr0 (show hv.toNat > 0 by omega), by omega⟩
    · obtain ⟨⟨e, he, hne⟩, _⟩ := heof0 hr0 (show hv.toNat = 0 by omega)
      rw [hbid1'] at he; exact ⟨e, heofP e he, hne⟩
    · obtain ⟨⟨e, he, hne⟩, hbud⟩ := heof0 hr0 (show hv.toNat = 0 by omega)
      rw [hbid1'] at he; exact ⟨hbud, fun _ => ⟨e, heofP e he, hne⟩⟩

  case eofc =>
    intro gz' r' a0 ha hr' _ ha0 ha'
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha
    subst ha
    have e1 : a0 = A := by rw [hav0] at ha0; exact (Option.some.inj ha0).symm
    have hav5'' := hav5'
    rw [hb2'] at hav5''
    have e2 : a0 = A + hv.toNat := by rw [hav5''] at ha'; exact (Option.some.inj ha').symm
    obtain ⟨⟨e, he, hne⟩, _⟩ := heof0 hr0 (show hv.toNat = 0 by omega)
    rw [hbid1'] at he
    have := heofP e he
    rw [hb2'] at this
    exact ⟨e, this, hne⟩

end Zlib.Proof
