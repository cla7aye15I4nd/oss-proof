import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf7
import Zlib.Proof.Gzlib.SeekCopy
import Zlib.Proof.Gzwrite.InvTransfer

/-! # `gzvprintf`, segment 9: the `vsnprintf` call (`Zlib.Proof.GzwriteApiVprintf8`)

`len = vsnprintf(next, state->size, format, va);` against the libc model (`vsnprintfSpec`, `PrintfPre true` /
`PrintfPost`): the destination `in + (o + a)` is writable for `size` bytes (`o + a + size ≤ 2·size ≤` the block),
the format is the caller's `safe_fmt` string (unchanged since entry: disjoint from the handle, `errno`,
`strerror`), and `va` is the abstract `.vaList true` token (the model never reads the variadic arguments).
The write lands after the pending input, so the coherent step is kept (`gzwInv_transfer`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

abbrev gzwaVprintfRegsL (gz : BlockId) (fmtPtr nx : Val) (r : BitVec 32) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
    ("next", nx, (CTy.int .i8).ptr), ("ret", .int .i32 0, .int .i32), ("len", .int .i32 r, .int .i32),
    ("va", .vaList true, CTy.vaList), ("format", fmtPtr, (CTy.int .i8).const_.ptr),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- Named continuation: `gzvprintf` from `if (len == 0 || (unsigned)len >= state->size || next[size - 1] != 0)`
on: the `size` output bytes at `in + (o + a)` are initialised, the pending input and the stream fields unchanged. -/
def GzwaVprintfTail10HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m2 : Mem) (os2 : OSState)
    (gw2 : GzWitness) (ib : BlockId) (blk2 : Block) (sz o a : Nat) (r : BitVec 32),
    GzStateInv prog.tags gEnv m gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2 → gw2.in? = some ib →
    m2.blocks ib = some blk2 → 2 * sz ≤ blk2.size →
    (∀ j < sz, ∃ u : UInt8, blk2.bytes (o + a + j) = .byte u) →
    readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
    readNatField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a →
    readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
    o + a ≤ sz →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsL gw.gzBid fmtPtr (.ptr ib (Int64.ofNat (o + a))) r, stack := [], mem := m2, os := os2 }
      (gzwaVprintfTail.drop 10)

theorem gzwa_vp_seg9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {contracts : ContractEnv}
    (VS : CallSpec prog zlibPointerConfig (zlibExt userExt)) (hVS : VS = vsnprintfSpec h.prog_fns_vsnprintf
      (fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]))
    (hlu : contracts "vsnprintf" = some VS.toCallContract)
    (H10 : GzwaVprintfTail10HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail9HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m1 os1 gw1 ib inBlk sz o a hinv hfmt hdj F1 hinw hb h2sz hsz hpos hin hav hni hoa hsk hk
  subst hVS
  obtain ⟨bf, of_, rfl, hfok⟩ := id hfmt
  have hb1 : gw1.gzBid = gw.gzBid := F1.1.2.2.2.1
  have hinv1 := F1.1.2.2.2.2.2.1
  have hgzb := hinv1.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := id hinv1
  rw [hb1] at hgzb hpath_f
  have hok_g := gzStateLayoutOK_of_init h
  have hsat := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsz).2
  dsimp only [gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_vsnprintf ?_
  (try dsimp only [CTy.unqual]); rw [hlu]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk]
  gz_read h, hsat, "size"
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  dsimp only [vsnprintfSpec, CallSpec.of_ext, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
    List.length, List.take, List.drop, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop, List.reverse,
    List.reverseAux, List.append, Sem.ofIntCast, IntKind.bits, bind, Option.bind, pure, Pure.pure, guard,
    Nat.reduceAdd, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
  simp only [Bool.false_eq_true, ↓reduceIte, IntKind.signed, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, beq_self_eq_true]
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hsz
  have hszN : (BitVec.setWidth 64 (BitVec.ofNat 32 sz)).toNat = sz := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hsz_lt]; exact Nat.mod_eq_of_lt (by omega)
  have hib_own : ib ∈ gw1.ownedList := by simp [GzWitness.ownedList, hinw]
  obtain ⟨blkP, hbP, _, hperm⟩ := hinv1.owned_heap ib hib_own
  rw [hb] at hbP; cases hbP
  have hbsz := block_size_lt_2_63 inBlk
  have hoo : (Int64.ofNat (o + a)).toInt = ((o + a : Nat) : Int) := int64_ofNat_toInt_of_lt (by omega)
  obtain ⟨hlib1, _, _, _, _, _, _, hfr1, hnew1, _, hstrc1, hfp1, _⟩ := F1.1
  -- the format string is untouched since entry
  have hbf_live : (m.blocks bf).isSome = true := by
    obtain ⟨flen, _, _, hsl, _⟩ := hfok
    obtain ⟨_, hbf, _⟩ := strlenAt_spec hsl; rw [hbf]; rfl
  have hbfE : m1.blocks bf = m.blocks bf := by
    refine hfp1.1 bf hbf_live ?_
    intro hal
    have hd := hdj bf rfl
    rcases hal with h1 | h1 | h1 | h1 | h1
    · exact hd (Or.inl h1)
    · by_cases h0 : bf ∈ gw.ownedList
      · exact hd (Or.inl h0)
      · have := hnew1 bf h1 h0; rw [Option.isNone_iff_eq_none] at this; rw [this] at hbf_live; cases hbf_live
    · exact hd (Or.inr (Or.inl h1))
    · exact hd (Or.inr (Or.inr h1))
    · rcases hstrc1 bf h1 with h2 | h2
      · exact hd (Or.inr (Or.inr h2))
      · rw [Option.isNone_iff_eq_none] at h2; rw [h2] at hbf_live; cases hbf_live
  have hfok1 : Libc.printfFmtOk m1 bf of_ := printfFmtOk_of_blocks_eq hbfE hfok
  refine ⟨⟨hlib1.validErrno, _, _, bf, of_, [.vaList true], rfl, fun _ => ⟨[], rfl⟩, hfok1,
    Or.inr ⟨ib, _, rfl, validWritableRange_iff.mpr ⟨inBlk, hb, hperm, inBounds_iff.mpr ⟨by rw [hoo]; omega,
      by rw [hszN, hoo]; simp; omega⟩⟩⟩⟩, fun rv m2 os2 hpo => ?_⟩
  obtain ⟨hle2, hos2, buf', sz', bf', of', rest', ret, hargs', hrv, hcase⟩ := hpo
  simp only [List.cons.injEq] at hargs'
  obtain ⟨hbuf', hsz', _, _⟩ := hargs'
  have hszE : sz' = BitVec.setWidth 64 (BitVec.ofNat 32 sz) := by cases hsz'; rfl
  subst hszE
  rcases hcase with ⟨hz, _⟩ | ⟨_, bb, ob, outBytes, hbbE, hlenO, _, hoth, herr_m, _, hbb⟩
  · rw [hszN] at hz; omega
  rw [← hbuf'] at hbbE
  simp only [Val.ptr.injEq] at hbbE
  obtain ⟨rfl, rfl⟩ := hbbE
  have hgz_ne_err : gw.gzBid ≠ os1.errnoBlk := by
    rw [hlib1.2.2.errnoBlkEq, ← hb1]; exact (hfr1 _ (by simp [GzWitness.ownedList])).2
  have hib_ne_err : ib ≠ os1.errnoBlk := by
    rw [hlib1.2.2.errnoBlkEq]; exact (hfr1 _ hib_own).2
  have hgz_ib : gw.gzBid ≠ ib := hb1 ▸ gzw_ne_in hinv1.1 hinw (by simp [GzWitness.ownedList])
  have hgz2 : m2.blocks gw.gzBid = m1.blocks gw.gzBid := hoth _ hgz_ib hgz_ne_err
  obtain ⟨blk2, hb2, hwa, hstrl⟩ := hbb hib_ne_err inBlk hb
  have E := OSLocalEffect.of_snprintf_ok hlib1.validErrno (by rw [hb]; rfl) hib_ne_err hle2 hoth herr_m hbb
  have hmode1 := F1.1.2.2.2.2.2.2.1
  have hsz1' : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz := by rw [hb1]; exact hsz
  have hin1' : readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by rw [hb1]; exact hin
  have hgz2' : m2.blocks gw1.gzBid = m1.blocks gw1.gzBid := by rw [hb1]; exact hgz2
  have hoT : (Int64.ofNat (o + a)).toInt.toNat = o + a := by rw [hoo]; rfl
  obtain ⟨ibc, blkc, hinwc, hbc, _, nIc, aIc, hnic, havc, hclc⟩ := gzww_inClause_of_inv hinv1 hmode1 hsz1' hpos
  rw [hinw] at hinwc; cases hinwc
  rw [hb] at hbc; cases hbc
  rw [hb1, hni] at hnic; cases hnic
  rw [hb1, hav] at havc; cases havc
  have hinv2 : GzStateInvBase true true true prog.tags gEnv m2 gw1 :=
    gzwInv_transfer hinv1 hmode1 hsz1' hpos hin1'
      (fun _ _ _ _ _ _ => readField?_congr_block prog.tags hgz2')
      (fun _ _ => readField?_congr_block prog.tags hgz2')
      (fun s p hs hp => ⟨s, p, by rw [readIntField?_congr_block prog.tags hgz2']; exact hs,
        by rw [readIntField?_congr_block prog.tags hgz2']; exact hp, rfl, by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, f10, _, _, _, _, _, _, _, _, b6, _⟩ := id hinv1
          rw [f10] at hs; cases hs; exact b6, Int.le_refl _⟩)
      (fun _ _ _ _ => readField?_congr_block prog.tags hgz2')
      (HeapRwBlock.congr_blocks hgz2' hinv1.2.1)
      (fun b hbo _ hbi => hoth b hbi (by rw [hlib1.2.2.errnoBlkEq]; exact (hfr1 b hbo).2))
      (fun blk1 hb1' => by
        rw [hb] at hb1'; cases hb1'
        refine ⟨blk2, hb2, hwa.1, fun _ => ⟨.ptr ib (Int64.ofNat o), a,
          by rw [readField?_congr_block prog.tags hgz2', hb1]; exact hni,
          by rw [readNatField?_congr_block prog.tags hgz2', hb1]; exact hav, ?_⟩⟩
        rcases hclc with ⟨h0, hn⟩ | ⟨o', ho', hle', hby⟩
        · exact Or.inl ⟨h0, hn⟩
        · refine Or.inr ⟨o', ho', hle', fun j hj => ?_⟩
          have hoo' : o' = o := by
            simp only [Val.ptr.injEq, true_and] at ho'
            have e1 := int64_ofNat_toInt_of_lt (x := o) (by omega)
            have e2 := int64_ofNat_toInt_of_lt (x := o') (by omega)
            have := congrArg Int64.toInt ho'
            rw [e1, e2] at this; omega
          subst hoo'
          rw [hwa.2, hoT]
          split
          · omega
          · exact hby j hj)
  have hmode2 : readIntField? prog.tags m2 (.ptr gw1.gzBid 0) "gz_state" "mode" = some 31153 := by
    rw [readIntField?_congr_block prog.tags hgz2']; exact hmode1
  have S := gzw_frozenStep_localMB (gzww_pre_of_post F1.1) E
    (fun b hb' => by
      rcases hb' with ht | hb'
      · exact absurd ht (touchesBlock_nil b)
      · subst hb'; exact hib_own) hinv2 hmode2 (gzStrmMsgSafe_of_write hmode2)
  have F2 := gzw_frozenStepPost_trans F1 S
  have hbytes : ∀ j < sz, ∃ u : UInt8, blk2.bytes (o + a + j) = .byte u := fun j hj => by
    rw [hwa.2, hoT]
    simp only [List.length_map, hlenO, hszN]
    split
    · rw [show o + a + j - (o + a) = j by omega, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
      exact ⟨_, rfl⟩
    · omega
  have h2sz2 : 2 * sz ≤ blk2.size := by have := hwa.1.1; omega
  subst hrv
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, ?_⟩
  refine vcCast_int rfl ⟨vst_int _, vcBindVal_int_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  exact H10 m os gw _ k m2 os2 gw1 ib blk2 sz o a _ hinv (by rw [hos2]; exact F2) hinw hb2 h2sz2 hbytes
    (by rw [readNatField?_congr_block prog.tags hgz2]; exact hsz) hpos
    (by rw [readField?_congr_block prog.tags hgz2]; exact hin)
    (by rw [readNatField?_congr_block prog.tags hgz2]; exact hav)
    (by rw [readField?_congr_block prog.tags hgz2]; exact hni) hoa
    (by rw [readIntField?_congr_block prog.tags hgz2]; exact hsk) hk

/-- `gzvprintf` against the corrected spec, from the callee specs and the named tail `GzwaVprintfTail10HypC`
(from the `len` checks on). -/
theorem gzwa_vprintf_vc_of_tail10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hlu_e : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (V : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (Zlib.Proof.GzwVacatePostR prog gEnv m0 os0))
    (hlu_i : specs.toContracts "gz_init" = some I.spec.toCallContract)
    (hlu_z : specs.toContracts "gz_zero" = some Zc.spec.toCallContract)
    (hlu_v : specs.toContracts "gz_vacate" = some V.spec.toCallContract)
    (hlu_p : specs.toContracts "vsnprintf" = some (vsnprintfSpec (cfg := zlibPointerConfig) (ext := zlibExt userExt)
      h.prog_fns_vsnprintf
      (fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])).toCallContract)
    (H10 : GzwaVprintfTail10HypC prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzvprintf (annotateCStmt {} gzwriteTU_fn_gzvprintf.body)
      (GzwaVprintfPreC prog gEnv m0 os0) (GzwaVprintfPostC prog gEnv m0 os0) :=
  gzwa_vprintf_vcC h userExt specs hlu_e
    (gzwa_vp_seg2 h I Zc hlu_i hlu_z
      (gzwa_vp_seg4 h V hlu_v
        (gzwa_vp_seg6 h
          (gzwa_vp_seg7 h
            (gzwa_vp_seg8 h
              (gzwa_vp_seg9 h _ rfl hlu_p H10))))))

end Zlib.Proof.GzwriteApi
