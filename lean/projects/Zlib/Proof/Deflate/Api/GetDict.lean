import Zlib.Proof.Deflate.Api.Pending
import Zlib.Proof.Deflate.Api.Tune

/-!
# `deflateGetDictionary` (`ContractSafe`) (`Zlib.Proof.DeflateApiGetDict`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

def DeflateGetDictPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr dictPtr dlenPtr, args = [strmPtr, dictPtr, dlenPtr] ∧
    (strmPtr = .null ∨
     ∃ sb soff dw wsize, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       DeflateStateInv prog.tags gEnv m strmPtr dw ∧ sb ∉ dw.ownedList ∧
       readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize ∧
       (dictPtr = .null ∨ (Writable m dictPtr (DeflateDictionaryLength prog.tags m (.ptr dw.stBid 0) wsize) ∧
          (∀ db doff, dictPtr = .ptr db doff → db ∉ dw.ownedList) ∧
          SeparatedSlices dictPtr (DeflateDictionaryLength prog.tags m (.ptr dw.stBid 0) wsize)
            strmPtr (sizeofTy prog.tags (.structTy "z_stream_s")))) ∧
       (dlenPtr = .null ∨ (TypedCell prog.tags m dlenPtr (.int .u32) ∧
          (∀ lb loff, dlenPtr = .ptr lb loff → lb ∉ dw.ownedList) ∧
          SeparatedSlices dlenPtr (sizeofTy prog.tags (.int .u32)) strmPtr
            (sizeofTy prog.tags (.structTy "z_stream_s")))))

def GDRanges (tags : TypeEnv) (strmPtr dictPtr dlenPtr : Val) (mr : List (BlockId × Nat × Nat)) : Prop :=
  ∀ rg ∈ mr,
    (∃ db doff len, dictPtr = .ptr db doff ∧ rg.1 = db ∧
      0 < len ∧ doff.toInt.toNat ≤ rg.2.1 ∧ rg.2.2 ≤ doff.toInt.toNat + len ∧
      SeparatedSlices dictPtr len strmPtr (sizeofTy tags (.structTy "z_stream_s"))) ∨
    (∃ lb loff, dlenPtr = .ptr lb loff ∧ rg.1 = lb ∧ loff.toInt.toNat ≤ rg.2.1 ∧
      rg.2.2 ≤ loff.toInt.toNat + IntKind.u32.bytes)

def DeflateGetDictPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr dictPtr dlenPtr r, args = [strmPtr, dictPtr, dlenPtr] ∧ ret = .int .i32 r ∧
    (MemBlocksUnchanged m m' ∨
     ∃ sb soff mr, strmPtr = .ptr sb soff ∧
       LocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False) ∧
       GDRanges prog.tags strmPtr dictPtr dlenPtr mr)

def deflateGetDictAnn : AnnStmt :=
  annotateCStmt {} deflateTU_fn_deflateGetDictionary.body

theorem deflateGetDictAnn_erase :
    deflateGetDictAnn.erase = deflateTU_fn_deflateGetDictionary.body :=
  erase_annotateCStmt {} deflateTU_fn_deflateGetDictionary.body

noncomputable def gdSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (deflateStateCheckSpec h userExt).spec)
    (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt))

theorem gdRanges_rw {tags : TypeEnv} {m : Mem} {strmPtr dictPtr dlenPtr : Val} {mr : List (BlockId × Nat × Nat)}
    (hr : GDRanges tags strmPtr dictPtr dlenPtr mr)
    (hd : ∀ db doff, dictPtr = .ptr db doff → ∃ blk, m.blocks db = some blk ∧ blk.perm = .rw)
    (hl : ∀ lb loff, dlenPtr = .ptr lb loff → ∃ blk, m.blocks lb = some blk ∧ blk.perm = .rw) :
    ∀ rg ∈ mr, ∃ blk, m.blocks rg.1 = some blk ∧ blk.perm = .rw := by
  intro rg hrg
  rcases hr rg hrg with ⟨db, doff, len, h1, h2, _, _, _, _⟩ | ⟨lb, loff, h1, h2, _, _⟩
  · rw [h2]; exact hd db doff h1
  · rw [h2]; exact hl lb loff h1

theorem writeVal_uInt_eq (m : Mem) (b : BlockId) (off : Int64) (v : Val) :
    Sem.writeVal m b off (.typedef "uInt" (.int .u32)) v = Sem.writeVal m b off (.int .u32) v := rfl

theorem evalPtrAdd_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {wb : BlockId} {off : Int64}
    {wblk : Block} {idx : Int} {el : CTy} (hsz1 : sizeofTy tags el = 1) (hb : m.blocks wb = some wblk)
    (h0 : 0 ≤ off.toInt + idx) (h1 : off.toInt + idx ≤ wblk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr wb off) el idx = some (.ptr wb (Int64.ofInt (off.toInt + idx))) := by
  unfold Sem.evalPtrAdd
  by_cases hz : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [hz, ↓reduceIte]
    have hi : idx = 0 := by simp at hz; exact hz.1
    subst hi; simp only [Int.add_zero, Int64.ofInt_toInt]
  · simp only [Bool.not_eq_true] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    simp [hb, hsz1, bind, Option.bind, guard, h0, h1, Pure.pure]

theorem evalPtrAdd_u8' {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {wb : BlockId} {off : Int64}
    {wblk : Block} {idx t : Int} {el : CTy} (hsz1 : sizeofTy tags el = 1)
    (hb : m.blocks wb = some wblk) (ht : off.toInt + idx = t)
    (h0 : 0 ≤ t) (h1 : t ≤ wblk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr wb off) el idx = some (.ptr wb (Int64.ofInt t)) := by
  subst ht; exact evalPtrAdd_u8 hsz1 hb h0 h1

theorem sizeofTy_bytef (tags : TypeEnv) :
    sizeofTy tags (.typedef "Bytef" (.typedef "Byte" (.int .u8))) = 1 := by
  rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl

theorem memMutRange_of_written {m1 m2 : Mem} {bb : BlockId} {boff : Int64}
    {bytes : List MemByte} {bblk bblk2 : Block}
    (hb1 : m1.blocks bb = some bblk) (hnext : m1.nextBlock ≤ m2.nextBlock)
    (hother : ∀ x, x ≠ bb → m2.blocks x = m1.blocks x)
    (hb2 : m2.blocks bb = some bblk2) (hwa : BlockWrittenAt bblk bblk2 boff bytes) :
    MemMutRange m1 m2 bb boff.toInt.toNat (boff.toInt.toNat + bytes.length) := by
  refine ⟨hnext, hother, fun blk0 hb0 => ?_⟩
  rw [hb1] at hb0; cases hb0
  refine ⟨bblk2, hb2, hwa.1, fun idx hout => ?_⟩
  have hbw := hwa.2 idx
  have hnr : ¬ (boff.toInt.toNat ≤ idx ∧ idx < boff.toInt.toNat + bytes.length) := by omega
  simp only [hnr, ↓reduceIte] at hbw
  exact hbw

set_option hygiene false in
/-- `if (dictLength != Z_NULL) *dictLength = len; return Z_OK;` -/
macro "gd_tail" : tactic => `(tactic| (
  rcases hdlen_or with rfl | ⟨⟨lb, loff, lblk, rfl, hlb, hlp, hlin, hlal⟩, hldis⟩
  · dapi_steps
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    dapi_steps
    try refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    exact ⟨rfl, InflateAux.LibGlobalsOk.of_localEffect_rw hlib heff1 (gdRanges_rw hmr1 hdrw (fun _ _ h => by cases h)),
      .ptr sb soff, _, .null, 0, rfl, rfl, Or.inr ⟨sb, soff, _, rfl, heff1, hmr1⟩⟩
  · dapi_steps
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    obtain ⟨lblk1, hlb1, hmeta_l⟩ : ∃ lblk1, m1.blocks lb = some lblk1 ∧ BlockMetaEq lblk lblk1 := by
      by_cases htm : TouchesBlock mr1 lb
      · obtain ⟨b', hb', hm', _⟩ := heff1.2.2.2.1 lb lblk hlb (Or.inl htm) id; exact ⟨b', hb', hm'⟩
      · exact ⟨lblk, (heff1.2.2.1 lb (by simp [hlb]) htm id id).trans hlb, BlockMetaEq.refl lblk⟩
    have hlin1 : Mem.inBounds lblk1 loff (sizeofTy prog.tags (.int .u32)) = true := by
      simpa [Mem.inBounds, hmeta_l.1] using hlin
    have hlal1 : Mem.isAligned lblk1 loff (alignofTy prog.tags (.int .u32)) = true := by
      simpa [Mem.isAligned, hmeta_l.2.2.2.2] using hlal
    dapi_steps
    unfold vcAssignPlaceFinish
    dsimp only [Sem.assignOpToBin?, isAggTy, CTy.unqual]
    refine ⟨⟨_, hlb1⟩, (fun _ h => by cases h), ?_⟩
    dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual,
      CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [writeVal_uInt_eq]
    split
    · next m2 hwr2 =>
      have heff2 := writeVal_int_eff (os := os) hlb1 hwr2
      dapi_steps
      have heffT := LocalEffect.trans_pure heff1 heff2
      have hmrT : GDRanges prog.tags (.ptr sb soff) _ (.ptr lb loff) (mr1 ++ [(lb, loff.toInt.toNat, loff.toInt.toNat + IntKind.u32.bytes)]) :=
        fun rg hrg => by
          rcases List.mem_append.mp hrg with hh | hh
          · exact hmr1 rg hh
          · simp only [List.mem_singleton] at hh; subst hh
            exact Or.inr ⟨lb, loff, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
      exact ⟨rfl, InflateAux.LibGlobalsOk.of_localEffect_rw hlib heffT (gdRanges_rw hmrT hdrw
          (fun _ _ he => by injection he with e1 _; subst e1; exact ⟨lblk, hlb, hlp⟩)),
        .ptr sb soff, _, .ptr lb loff, 0, rfl, rfl, Or.inr ⟨sb, soff, _, rfl, heffT, hmrT⟩⟩
    · next hnone => exact absurd hnone (writeVal_u32_ne_none (os := os) hlb1 (hmeta_l.2.2.1.trans hlp) hlin1 hlal1 _)))

set_option hygiene false in
/-- Rest of `deflateGetDictionary` after `len` is clamped to `lenN`. -/
macro "gd_rest" : tactic => `(tactic| (
  rcases hdict_or with rfl | ⟨⟨db, doff, dblk, rfl, hdb, hdp, hdin⟩, hddis, hdsep⟩
  · refine ⟨nofun, ?_⟩
    dapi_steps
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have heff1 : LocalEffect m m_chk os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
      LocalEffect.of_roExt (MemUnchanged.roExt hmu)
    have hmr1 : GDRanges prog.tags (.ptr sb soff) Val.null dlenPtr [] := fun _ h => by cases h
    have hdrw : ∀ db doff, (Val.null : Val) = .ptr db doff → ∃ blk, m.blocks db = some blk ∧ blk.perm = .rw :=
      fun _ _ h => by cases h
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    generalize hmr : ([] : List (BlockId × Nat × Nat)) = mr1 at heff1 hmr1
    generalize hm1 : m_chk = m1 at *
    gd_tail
  · refine ⟨nofun, ?_⟩
    dapi_steps
    have hdrw : ∀ db' doff', Val.ptr db doff = .ptr db' doff' → ∃ blk, m.blocks db' = some blk ∧ blk.perm = .rw :=
      fun _ _ he => by injection he with e1 _; subst e1; exact ⟨dblk, hdb, hdp⟩
    by_cases hl0 : lenN = 0
    · subst hl0
      refine ⟨fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩, fun hc => False.elim (hc (by decide))⟩
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have heff1 : LocalEffect m m_chk os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
        LocalEffect.of_roExt (MemUnchanged.roExt hmu)
      have hmr1 : GDRanges prog.tags (.ptr sb soff) (.ptr db doff) dlenPtr [] := fun _ h => by cases h
      generalize hmr : ([] : List (BlockId × Nat × Nat)) = mr1 at heff1 hmr1
      generalize hm1 : m_chk = m1 at *
      gd_tail
    · have hlbv : BitVec.ofNat IntKind.u32.bits lenN ≠ 0 := by
        intro hz; have := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by show lenN < 2 ^ 32; omega)] at this; exact hl0 this
      refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩,
        fun hc => False.elim (hc hlbv)⟩, fun hc => False.elim (hc (by decide))⟩
      simp only [hgz_mcp, hec_mcp, h.prog_fnProtos_memcpy]
      change match (gdSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
      rw [hctr_mcp]; dsimp only [CallSpec.toCallContract]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      dapi_steps
      refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) r_win ?_
      refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) hss_rf ?_
      dapi_steps
      obtain ⟨wblk, hwb, _, hwp, hwsz, _⟩ := hwinh
      have hss_nat : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by show ss < 2 ^ 32; omega)
      have hla_nat : (BitVec.ofNat IntKind.u32.bits la).toNat = la := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by show la < 2 ^ 32; omega)
      have hln_nat : (BitVec.ofNat IntKind.u32.bits lenN).toNat = lenN := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by show lenN < 2 ^ 32; omega)
      have hlim_w := wblk.sizeLt; rw [ptrDiffLimit_val] at hlim_w
      have hss_toInt : (Int64.ofInt (ss : Int)).toInt = ss := int64_ofInt_toInt (by omega) (by omega)
      have hsl_toInt : (Int64.ofInt ((ss + la : Nat) : Int)).toInt = ((ss + la : Nat) : Int) :=
        int64_ofInt_toInt (by omega) (by omega)
      simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
        Bool.true_or, Bool.false_eq_true, ↓reduceIte, Option.map, hss_nat]
      rw [evalPtrAdd_u8' (t := (ss : Int)) (sizeofTy_bytef _) hwb (by simp) (by omega) (by omega)]
      dsimp only
      refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) hla_rf ?_
      dapi_steps
      simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
        Bool.true_or, Bool.false_eq_true, ↓reduceIte, Option.map, hla_nat]
      rw [evalPtrAdd_u8' (t := ((ss + la : Nat) : Int)) (sizeofTy_bytef _) hwb (by rw [hss_toInt]; omega) (by omega) (by omega)]
      dsimp only
      dapi_steps
      rw [vcBinary_ptr_sub_int]
      simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
        Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Option.map, hln_nat]
      rw [evalPtrAdd_u8' (t := ((ss + la - lenN : Nat) : Int)) (sizeofTy_bytef _) hwb
        (by rw [hsl_toInt]; omega) (by omega) (by omega)]
      dsimp only
      rw [show (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).paramTys =
          [.ptr .void, .ptr (.const_ .void), .int .u64] from rfl,
        show (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).variadic = false from rfl]
      simp only [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        List.length_cons, List.length_nil, bind, Option.bind, guard, Pure.pure,
        List.zip, List.zipWith, List.mapM, List.mapM.loop, List.reverse, List.reverseAux, hln_nat,
        BitVec.ofInt_natCast]
      simp only [Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hdb_c : m_chk.blocks db = some dblk := (hmu.2 db).trans hdb
      have hdb_not := hddis db doff rfl
      have hne_db_wb : db ≠ dw.winBid := fun heq => hdb_not (heq ▸ by simp [DeflateWitness.ownedList])
      have h0_doff : 0 ≤ doff.toInt := (inBounds_iff.mp hdin).1
      have hsz_doff := (inBounds_iff.mp hdin).2
      rw [hdict_len] at hsz_doff
      have hln64 : (BitVec.ofNat 64 lenN).toNat = lenN := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hsrc_toInt : (Int64.ofInt ((ss + la - lenN : Nat) : Int)).toInt = ((ss + la - lenN : Nat) : Int) :=
        int64_ofInt_toInt (by omega) (by omega)
      have hrd1 := readBytes_of_bounds (len := lenN) hwb
        (inBounds_iff.mpr ⟨by rw [hsrc_toInt]; omega, by rw [hsrc_toInt, Int.toNat_natCast]; omega⟩)
      refine ⟨⟨db, dw.winBid, doff, _, BitVec.ofNat 64 lenN, _, rfl,
        by simp [Libc.ptrDisjointOrEq, hne_db_wb], by show m_chk.readBytes dw.winBid _ (BitVec.ofNat 64 lenN).toNat = _; rw [hln64]; exact hrd1,
        validWritableRange_iff.mpr ⟨dblk, hdb_c, hdp, inBounds_iff.mpr ⟨h0_doff, by
          show doff.toInt.toNat + (BitVec.ofNat 64 lenN).toNat ≤ dblk.size; rw [hln64]; omega⟩⟩⟩, ?_⟩
      intro rv_m1 m1 os1 hpo_m1
      rcases hpo_m1 with ⟨bd1, bs1', od1, os1', nn1, hargs1, rfl, hos1, hle1, hoth1, hwr1⟩
      subst os1
      injection hargs1 with h0 h12; injection h0 with h1 h2; subst h1 h2
      injection h12 with h3 h45; injection h3 with h4 h5; subst h4 h5
      injection h45 with h6; injection h6 with _ h7; subst h7
      obtain ⟨dblk1, hdb1, hwa1⟩ := hwr1 dblk _ hdb_c (by show m_chk.readBytes dw.winBid _ (BitVec.ofNat 64 lenN).toNat = _; rw [hln64]; exact hrd1)
      have hmut := memMutRange_of_written hdb_c hle1 hoth1 hdb1 hwa1
      have heffm := LocalEffect.of_memMutRange (os := os) hmut (by simp [hdb_c])
      obtain ⟨mr1, hmr1, heff1⟩ : ∃ mr1, GDRanges prog.tags (.ptr sb soff) (.ptr db doff) dlenPtr mr1 ∧
          LocalEffect m m1 os os mr1 (fun _ => False) (fun _ => False) (fun _ => False) :=
        ⟨_, fun rg hrg => by
          simp only [List.mem_singleton] at hrg; subst hrg
          refine Or.inl ⟨db, doff, lenN, rfl, rfl, Nat.pos_of_ne_zero hl0, Nat.le_refl _, by simp, ?_⟩
          have hlenEq : min wsize (ss + la) = lenN := by omega
          simpa [hdict_len, hlenEq] using hdsep,
          LocalEffect.step_roExt_left (MemUnchanged.roExt hmu) heffm⟩
      gd_tail))

theorem deflateGetDict_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (gdSpecs h userExt)
      deflateTU_fn_deflateGetDictionary deflateGetDictAnn
      (DeflateGetDictPre prog gEnv m0 os0) (DeflateGetDictPost prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  let fmcp : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)
  have hsym_chk : fchk.spec.sym = "deflateStateCheck" := fchk.sym_eq
  have hsym_mcp : fmcp.sym = "memcpy" := rfl
  have hctr_mcp : (gdSpecs h userExt).toContracts "memcpy" = some fmcp.toCallContract := by
    dsimp only [gdSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_mcp, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (gdSpecs h userExt).toContracts "deflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [gdSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_mcp]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hgz_mcp : gEnv.lookup "memcpy" = none := h.base.gEnv_lookup_none "memcpy" (by decide)
  have hec_mcp : Sem.enumConst? prog.tags "memcpy" = none := by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, dictPtr, dlenPtr, rfl, hst_or⟩
  dsimp only [deflateTU_fn_deflateGetDictionary, deflateGetDictAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  have hs4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl
  have ha4 : alignofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; rfl
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by rw [hs4, ptrDiffLimit_val]; decide, by rw [ha4]; decide, rfl, ?_⟩
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  dapi_steps
  rcases hst_or with rfl | ⟨sb, soff, dw, wsize, rfl, htc, hdw, hsb_not, r_ws, hdict_or, hdlen_or⟩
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
    exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', .null, dictPtr, dlenPtr, _, rfl, rfl, Or.inl hmu⟩,
      fun hc => False.elim (hc (by decide))⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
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
    have hdw_c : DeflateStateInv prog.tags gEnv m_chk (.ptr sb soff) dw := DeflateStateInv.congr_all hmu.2 hdw
    have hst_f := hdw_c.1.2.2.1
    rcases hdw_c.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw_c, _⟩
    rcases hw_c with ⟨wbits, ws', _, wz, _, r_ws', _, r_wz, hwb9, hwb15, hws_eq, _, hwz_eq, r_win, hwinh,
      _, _, _, _, _, hpos_c⟩
    rcases hpos_c with ⟨_, _, _, _, ss, _, la, _, _, _, _, _, _, _, hwat, wblk1,
      _, _, _, _, r_ss, _, r_la, _, _, _, _, _, _, _, _, _, hss_la, _, hss_hw, _⟩
    have hws_eq' : wsize = ws' := by
      have := r_ws'.symm.trans ((readNatField?_congr_block prog.tags (hmu.2 dw.stBid)).trans r_ws)
      exact (Option.some.inj this).symm
    subst hws_eq'
    have hdict_len : DeflateDictionaryLength prog.tags m (.ptr dw.stBid 0) wsize = min wsize (ss + la) := by
      unfold DeflateDictionaryLength
      simp only [← readNatField?_congr_block prog.tags (hmu.2 dw.stBid), r_ss, r_la, Option.getD_some]
    -- `s = strm->state;`
    refine vcExprR_arrow_readField?_schema hok_s
      (pty := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))
      (sty := .typedef "z_stream" (.structTy "z_stream_s"))
      (fd := (zStreamSchema.field? "state").getD ⟨"", 0, .void, 0, 0⟩)
      rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hst_f ?_
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte, Sem.assignOpToBin?, vcBindVal]
    refine ⟨by decide, rfl, Or.inr ⟨dw.stBid, 0, rfl⟩, ?_⟩; rintro _ rfl
    obtain ⟨_, hss_rf⟩ := InflateAux.readField?_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl r_ss
    obtain ⟨_, hla_rf⟩ := InflateAux.readField?_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl r_la
    -- `len = s->strstart + s->lookahead;`
    dapi_steps
    refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hss_rf ?_
    refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hla_rf ?_
    dapi_steps
    have hws_bd := wsize_bounds_of_pow hwb9 hwb15 hws_eq
    rw [BitVec.ofNat_add_ofNat]
    have hsl_lt : ss + la < 2 ^ 32 := by omega
    have hA : (BitVec.ofNat IntKind.u32.bits (ss + la)).toNat = ss + la := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsl_lt
    have hB : (BitVec.ofNat IntKind.u32.bits wsize).toNat = wsize := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by show wsize < 2 ^ 32; omega)
    obtain ⟨_, hws_rf⟩ := InflateAux.readField?_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl
      ((readNatField?_congr_block prog.tags (hmu.2 dw.stBid)).trans r_ws)
    refine ⟨⟨_, rfl⟩, ?_⟩
    refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hws_rf ?_
    dapi_steps
    simp only [hA, hB]
    by_cases hgt : wsize < ss + la
    · have hc : (decide ((ss + la : Nat) > (wsize : Int)) = true) := by simp; omega
      simp only [hc, ↓reduceIte]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) hws_rf ?_
      dapi_steps
      refine ⟨⟨_, rfl⟩, ?_⟩
      obtain ⟨lenN, hlenN⟩ : ∃ n, n = wsize := ⟨_, rfl⟩
      rw [← hlenN]
      have hlen_ws : lenN ≤ wsize := by omega
      have hlen_sl : lenN ≤ ss + la := by omega
      gd_rest
    · have hc : ¬ (decide ((ss + la : Nat) > (wsize : Int)) = true) := by simp; omega
      simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      dapi_steps
      obtain ⟨lenN, hlenN⟩ : ∃ n, n = ss + la := ⟨_, rfl⟩
      rw [← hlenN]
      have hlen_ws : lenN ≤ wsize := by omega
      have hlen_sl : lenN ≤ ss + la := by omega
      gd_rest

noncomputable def deflateGetDictSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflateGetDictionary
      (DeflateGetDictPre prog gEnv m0 os0) (DeflateGetDictPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (gdSpecs h userExt)
    deflateTU_fn_deflateGetDictionary deflateGetDictAnn
    (DeflateGetDictPre prog gEnv m0 os0) (DeflateGetDictPost prog gEnv m0 os0)
    h.prog_fns_deflateGetDictionary deflateGetDictAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateGetDictionary] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, dp0, lp0, rfl, hpre_or⟩ ⟨hos, _, sp1, dp1, lp1, r, hargs1, _, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1 ha2 ha3 hos
      rcases hpost_or with hmu | ⟨sb, so, mr, rfl, heff, hmr⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨_, _, _, _, _, _, _, _, _, hdo, hlo⟩
        · cases hbad
        refine ⟨mr, (fun _ => False), (fun _ => False), (fun _ => False), heff, fun x hx => ⟨?_, id⟩⟩
        rintro ⟨rg, hrg, hrx⟩
        rcases hmr rg hrg with ⟨db, doff, len, hd_eq, hrb, _, _, _, _⟩ | ⟨lb, loff, hl_eq, hrb, _, _⟩
        · rcases hdo with hbad | ⟨⟨_, _, dblk, hpt, hdb, _⟩, _, _⟩
          · rw [hbad] at hd_eq; cases hd_eq
          rw [hd_eq] at hpt; injection hpt with h1 _; subst h1
          exact hslot.not_mem_of_some hdb (hrb ▸ hrx ▸ hx)
        · rcases hlo with hbad | ⟨⟨_, _, lblk, hpt, hlb, _⟩, _⟩
          · rw [hbad] at hl_eq; cases hl_eq
          rw [hl_eq] at hpt; injection hpt with h1 _; subst h1
          exact hslot.not_mem_of_some hlb (hrb ▸ hrx ▸ hx))
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, dp, lp, r, hargs, hret, hdisj⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, dp, lp, r, hargs, hret, hdisj.imp
        (fun hmu => ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩)
        (fun ⟨sb, so, mr, h1, heff, hmr⟩ => ⟨sb, so, mr, h1, heff.post_ext hle hblks, hmr⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, dp, lp, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, dp, lp, rfl,
        hor.imp id fun ⟨sb, so, dw, ws, h1, htc, hdw, hn, hws, hdo, hlo⟩ => ?_⟩
      subst h1
      have hsb : ∃ sblk, m_clean.blocks sb = some sblk := by
        rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
      obtain ⟨stblk, hstb, _⟩ := DeflateStateInv.owned_heap hdw dw.stBid (by simp [DeflateWitness.ownedList])
      exact ⟨sb, so, dw, ws, rfl, TypedCell.slot hslot htc, DeflateStateInv.slot hslot hsb hdw, hn,
        (readNatField?_congr_block prog.tags (hslot.agree dw.stBid (hslot.not_mem_of_some hstb))).trans hws,
        hdo.imp id (fun ⟨⟨db, doff, dblk, hpt, hdb, hdp, hdin⟩, hd, hsep⟩ =>
          ⟨⟨db, doff, dblk, hpt, hslot.blocks_eq_of_some hdb, hdp, by
            simpa only [DeflateDictionaryLength, readNatField?_congr_block prog.tags (hslot.agree dw.stBid (hslot.not_mem_of_some hstb))] using hdin⟩,
            hd, by simpa only [DeflateDictionaryLength,
              readNatField?_congr_block prog.tags (hslot.agree dw.stBid (hslot.not_mem_of_some hstb))] using hsep⟩),
        hlo.imp id (fun ⟨ht, hd⟩ => ⟨TypedCell.slot hslot ht, hd⟩)⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, sp0, dp0, lp0, rfl, _⟩ ⟨rfl, hlib_a, sp1, dp1, lp1, r, hargs1, hret, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1 ha2 ha3
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, dp0, lp0, r, rfl, hret, ?_⟩
      rcases hpost_or with hmu | ⟨sb, so, mr, h1, heff, hmr⟩
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · exact Or.inr ⟨sb, so, mr, h1, heff.post_drop hslot (fun _ _ h => False.elim h), hmr⟩)
    (deflateGetDict_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Deflate.deflateGetDictionary_contract`. -/
theorem deflateGetDictionary_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateGetDictionary_contract := by
  let fspec := deflateGetDictSpec h userExt
  refine vcCallSafeSpec_to_ContractSafe h.prog_fns_deflateGetDictionary rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_deflateGetDictionary rfl
    (fun p hp => by simp [deflateTU_fn_deflateGetDictionary] at hp; rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    fspec.spec.toSafeSpec fspec.sym_eq fspec.variadic_eq fspec.retTy_eq
    (by dsimp only [CallSpec.toSafeSpec]; rw [fspec.paramTys_eq])
    (fun v owned m os args hInv hcp hawt _ _ => by
      obtain ⟨strm, dict, dlen, rfl, _, _, _⟩ := argsWellTyped_3 hawt
      rcases hcp with ⟨hsa, hdw_d, hopt_dl, hdisj_dl, hpd_dl⟩
      dsimp only [CallSpec.toSafeSpec]; rw [fspec.pre_eq]
      refine ⟨hInv.toLibGlobalsOk, strm, dict, dlen, rfl, ?_⟩
      rcases hsa with rfl | ⟨⟨sb, so, rfl, hhas⟩, htc, _⟩
      · exact Or.inl rfl
      · obtain ⟨dw, hdw, hnot_sb, hown, _⟩ := ZlibInv.lookup_deflate hInv hhas
        rcases hdw.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
          ⟨wbits, wsize, _, _, _, r_ws, _, _, hwb9, hwb15, hws_eq, _⟩, _⟩
        have hws_bd := wsize_bounds_of_pow hwb9 hwb15 hws_eq
        refine Or.inr ⟨sb, so, dw, wsize, rfl, htc, hdw, fun hm => hnot_sb (hown sb hm), r_ws, ?_, ?_⟩
        · rcases hdw_d with rfl | ⟨hdisj_d, hsep_d, hwr_d⟩
          · exact Or.inl rfl
          · right
            have hst_eq := hdw.1.2.2.1
            simp only [↓reduceIte, hst_eq, Option.getD_some, r_ws] at hwr_d hsep_d
            have hlen : DeflateDictionaryLength prog.tags m (.ptr dw.stBid 0) wsize ≤ 32768 :=
              Nat.le_trans (Nat.min_le_left _ _) hws_bd.2
            rw [Nat.min_eq_left hlen] at hwr_d hsep_d
            refine ⟨hwr_d, (fun db doff he hm => ?_), hsep_d⟩
            subst he; exact hdisj_d db rfl (hown db hm)
        · rcases hopt_dl with rfl | htc_dl
          · exact Or.inl rfl
          · right; refine ⟨htc_dl, (fun lb loff he => ?_), ?_⟩
            · subst he
              intro hmem
              exact hdisj_dl lb rfl (hown lb hmem)
            · exact hpd_dl)
    (fun v owned m os args ret m' os' hInv hcp hawt hdo hmodStream hpo => ?_)
  obtain ⟨strm, dict, dlen, rfl, _, _, _⟩ := argsWellTyped_3 hawt
  dsimp only [CallSpec.toSafeSpec] at hpo; rw [fspec.post_eq] at hpo
  rcases hpo with ⟨rfl, _, strm1, dict1, dlen1, r, hargs1, rfl, hpost_or⟩
  injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
  subst ha1 ha2 ha3
  rcases hpost_or with hmu | ⟨sb, so, mr, rfl, heff, hmr_ok⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), rfl, hInv.roExt (MemUnchanged.roExt hmu)⟩
  · rcases hcp with ⟨hsa, hdw, hopt_dl, hdisj_dl, hpd_dl⟩
    have hmr_rw : ∀ rg ∈ mr, ∃ blk, m.blocks rg.1 = some blk ∧ blk.perm = .rw := by
      intro rg hrg
      rcases hmr_ok rg hrg with ⟨db, doff, len, rfl, hrb, _, _, _, _⟩ | ⟨lb, loff, rfl, hrb, _, _⟩
      · rcases hdw with hbad | ⟨_, _, ⟨_, _, dblk, hpt, hdb, hdp, _⟩⟩
        · cases hbad
        cases hpt; exact ⟨dblk, hrb ▸ hdb, hdp⟩
      · rcases hopt_dl with hbad | ⟨_, _, lblk, hpt, hlb, hlp, _, _⟩
        · cases hbad
        cases hpt; exact ⟨lblk, hrb ▸ hlb, hlp⟩
    have hmr_not_own : ∀ b, TouchesBlock mr b → ¬ owned b := by
      rintro b ⟨rg, hrg, hrb⟩; subst hrb
      rcases hmr_ok rg hrg with ⟨db, doff, len, rfl, hrb, _, _, _, _⟩ | ⟨lb, loff, rfl, hrb, _, _⟩
      · rcases hdw with hbad | ⟨hdisj_d, _⟩; cases hbad; exact hrb ▸ hdisj_d db rfl
      · exact hrb ▸ hdisj_dl lb rfl
    rcases hsa with hbad | ⟨⟨sb', so', hbase, _⟩, hcell, _⟩
    · cases hbad
    injection hbase with h1 h2; subst h1 h2
    have hso0 : 0 ≤ so.toInt := by
      rcases hcell with ⟨_, _, _, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
    have hInv' := InflateAux.ZlibInv.mut_user_ranges
      (hmr_err := (fun ⟨rg, hrg, hrb⟩ => by
        rcases hmr_ok rg hrg with ⟨x, xo, len, rfl, hx, _, _, _, _⟩ | ⟨x, xo, rfl, hx, _, _⟩ <;>
          exact hdo (.ptr x xo) (by simp) x rfl (Or.inl (hx ▸ hrb))))
      hInv heff hmr_rw hmr_not_own
      (fun key k hbk => by
        by_cases hit : TouchesBlock mr key.1
        · have hms := hmodStream key k hbk (by
            obtain ⟨rg, hrg, hrb⟩ := hit
            rcases hmr_ok rg hrg with ⟨db, doff, len, rfl, hblock, _, _, _, _⟩ | ⟨lb, loff, rfl, hblock, _, _⟩
            · simp [Zlib.Deflate.deflateGetDictionary_contract, writes, PtrBlock, ← hrb, hblock]
            · simp [Zlib.Deflate.deflateGetDictionary_contract, writes, PtrBlock, ← hrb, hblock])
          have hkey_eq : key = (sb, so) := by
            rcases hms.2 with harg | ⟨_, _, _, hmulti, _⟩
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq] at harg
              exact Prod.ext harg.1.symm harg.2.symm
            · exact False.elim (by simp [Zlib.Deflate.deflateGetDictionary_contract] at hmulti)
          subst hkey_eq
          have hne : sb ≠ os'.errnoBlk := by
            obtain ⟨rg, hrg, hrb⟩ := hit
            rcases hmr_ok rg hrg with ⟨db, doff, len, rfl, hblock, _, _, _, _⟩ | ⟨lb, loff, rfl, hblock, _, _⟩
            · intro he
              exact hdo (.ptr db doff) (by simp) db rfl (Or.inl ((hblock.symm.trans hrb).trans he))
            · intro he
              exact hdo (.ptr lb loff) (by simp) lb rfl (Or.inl ((hblock.symm.trans hrb).trans he))
          have hdisj : ∀ rg ∈ mr, rg.1 = sb → rg.2.2 ≤ so.toInt.toNat ∨ so.toInt.toNat + 112 ≤ rg.2.1 := by
            intro rg hrg hrb
            rcases hmr_ok rg hrg with ⟨db, doff, len, hdptr, hblock, hpos, hlo, hhi, hsep⟩ | ⟨lb, loff, hlptr, hblock, hlo, hhi⟩
            · subst hdptr
              have he : db = sb := hblock.symm.trans hrb
              subst db
              rcases hdw with hbad | ⟨_, hdis, hwr⟩
              · cases hbad
              obtain ⟨_, _, dblk, hpt, _, _, hin⟩ := hwr
              cases hpt
              have h0 := (inBounds_iff.mp hin).1
              have hs : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
              rw [hs] at hsep
              simp [SeparatedSlices, Zlib.Spec.DisjointByteRanges] at hsep
              rcases hsep with hzero | hneq | hbefore | hafter
              · omega
              · exact False.elim (hneq he)
              · omega
              · omega
            · subst hlptr
              have he : lb = sb := hblock.symm.trans hrb
              subst lb
              rcases hopt_dl with hbad | ⟨_, _, blk, hpt, _, _, hin, _⟩
              · cases hbad
              cases hpt
              have h0 := (inBounds_iff.mp hin).1
              have layout := zStreamLayoutOK_of_init h
              have hs : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := layout.sizeEq
              have hw : sizeofTy prog.tags (.int .u32) = 4 := sizeofTy_int _ _
              simp only [SeparatedSlices, Zlib.Spec.DisjointByteRanges] at hpd_dl
              rw [hw, hs] at hpd_dl
              dsimp only [IntKind.bytes, IntKind.bits] at hhi
              rcases hpd_dl with h1 | h1 | h1 | h1 | h1
              · omega
              · omega
              · exact False.elim (h1 hrb)
              · omega
              · omega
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
          rcases hmr_ok rg hrg with ⟨db, doff, len, rfl, hrb, _, _, _, _⟩ | ⟨lb, loff, rfl, hrb, _, _⟩
          · exact Or.inr (Or.inr (Or.inl ⟨.ptr db doff, .head _, by simp [PtrBlock, hrb]⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨.ptr lb loff, .tail _ (.head _), by simp [PtrBlock, hrb]⟩))
        · exact False.elim h
        · exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), rfl, hInv'⟩

end Zlib.Proof.DeflateApi
