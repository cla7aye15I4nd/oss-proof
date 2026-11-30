import Zlib.Proof.Gzread.Load.Basic
import Zlib.Proof.Gzread.PostsCoh

/-! # `gz_skip_have` against a witness-coherent post (`Zlib.Proof.GzreadRdSkipHave`)

The spec `gzSkipHaveSpec` (`Zlib.Proof.GzreadLoad`) is stated against the frozen
`FrozenGzSkipHavePost`, whose step post is about an existentially chosen witness unrelated to the
caller's; a caller (`gz_skip`, `gzdirect`) cannot compose it (finding R1 in `GzreadRdSkip`).
Here the same body proof (copied verbatim from `gz_skip_have_vcFn`, only the last step differs) is
closed against `GzrdSkipHavePostV := ret = .void ∧ FrozenGzSkipHavePostCoh`, giving
`gzrdSkipHaveSpecCoh`; `gzrd_skipHaveFrozen_of_V` relates it to the frozen post. -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Extra clauses of the `gz_skip_have` post: `size` unchanged, and afterwards `x.have = 0 ∨ skip = 0`. -/
def GzrdSkipHaveExtra (tags : TypeEnv) (m : Mem) (args : List Val) (m' : Mem) : Prop :=
  ∀ gz, args = [.ptr gz 0] →
    readNatField? tags m' (.ptr gz 0) "gz_state" "size" = readNatField? tags m (.ptr gz 0) "gz_state" "size" ∧
    (∀ h' s', readNatField? tags m' (.ptr gz 0) "gzFile_s" "have" = some h' →
      readIntField? tags m' (.ptr gz 0) "gz_state" "skip" = some s' → h' = 0 ∨ s' = 0)

/-- Coherent `gz_skip_have` post, with the `void` return value stated unconditionally and the extra clauses. -/
def GzrdSkipHavePostV (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  (ret = .void ∧ GzrdSkipHaveExtra prog.tags m args m') ∧ FrozenGzSkipHavePostCoh prog gEnv m0 os0 m os args ret m' os'

theorem gzrd_skipHaveFrozen_of_V {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzSkipHavePre prog gEnv m0 os0 m os args) (h : GzrdSkipHavePostV prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzSkipHavePost prog gEnv m0 os0 m os args ret m' os' :=
  gzr_skipHaveFrozen_of_coh hp h.2

theorem gzrd_skipHave_finalCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {os : OSState} {gw : GzWitness}
    {xHave n : Nat} {xPos skip : Int}
    (hpre : GzReadStepPre prog gEnv m0 os0 m os gw)
    (heff : OSLocalEffect m m' os os (gzSkipHaveMr gw.gzBid) (fun _ => False) (fun _ => False) (fun _ => False))
    (hhave : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHave)
    (hpos : readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos)
    (hskip : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some skip)
    (hhave' : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "have" = some (xHave - n))
    (hpos' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + (n : Int)))
    (hskip' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "skip" = some (skip - (n : Int)))
    (hn1 : n ≤ xHave) (hn2 : (n : Int) ≤ skip) (hn3 : 0 < xHave → 0 < skip → 0 < n)
    (hnm : n = xHave ∨ (n : Int) = skip)
    (hnext : 0 < xHave → ∀ (xOff : Nat) (ob : BlockId), xOff < 2 ^ 40 →
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) →
      readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat (xOff + n)))) :
    GzrdSkipHavePostV prog gEnv m0 os0 m os [.ptr gw.gzBid 0] .void m' os := by
  refine ⟨⟨rfl, ?ex⟩, fun gwX hX hsX => ?_⟩
  case ex =>
    intro gz hgz
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hgz
    subst hgz
    obtain ⟨hlibE, hinvE, _, hfreshE, _, _⟩ := hpre
    obtain ⟨gblk, hgb, _⟩ := hinvE.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
    have hne : gw.gzBid ≠ os.errnoBlk := by
      rw [hlibE.2.2.errnoBlkEq]; exact (hfreshE gw.gzBid (by simp [GzWitness.ownedList])).2
    refine ⟨?_, fun h' s' h1 h2 => ?_⟩
    · unfold readNatField?
      rw [readField?_gz_of_osLocalEffect h heff hgb hne id (fun _ => rfl)
        (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
        (fun r hr _ => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; decide))]
    · rw [hhave'] at h1; rw [hskip'] at h2
      cases h1; cases h2
      rcases hnm with e | e
      · left; omega
      · right; omega
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hX
  have e := GzStateInvBase.gzr_witness_unique hpre.2.1 hsX.2.1 hX hpre.2.2.1
  subst e
  obtain ⟨hlib, hinv, hmode, hfresh, hstrV, hsafe⟩ := hpre
  obtain ⟨gblk, hgb, _⟩ := hinv.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hmode' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 := by
    unfold readIntField?
    rw [readField?_gz_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
      (fun r hr _ => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; decide))]
    exact hmode
  have hcore := gzSkipHave_inv h hlib hfresh hinv hmode heff hhave hpos hskip hhave' hpos' hskip' hn1 hn2 hnext
  have hfz := frozenGzReadStepPost_of_gzOnly ⟨hlib, hinv, hmode, hfresh, hstrV, hsafe⟩ heff
    (fun r hr => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> rfl) hcore hmode'
    (gzStrmMsgSafe_of_osLocalEffect h heff hgb hgz_ne_err id rfl
      (fun r hr _ => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; omega)) hsafe)
  refine ⟨rfl, rfl,
    fun ht => gzSkipHave_inv h hlib hfresh ht hmode heff hhave hpos hskip hhave' hpos' hskip' hn1 hn2 hnext,
    fun xh sk hxh hsk hxp hsp => ?_, hfz⟩
  rw [hhave] at hxh; cases hxh; rw [hskip] at hsk; cases hsk
  exact ⟨skip - n, hskip', by have := hn3 hxp hsp; omega⟩

theorem gzrd_skipHave_vcFnCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzreadTU_fn_gz_skip_have
      (annotateCStmt {} gzreadTU_fn_gz_skip_have.body) (GzSkipHavePre prog gEnv m0 os0)
      (GzrdSkipHavePostV prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨gw, rfl, hpre⟩
  dsimp only [gzreadTU_fn_gz_skip_have, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  gz_only_decls
  have hpre0 := hpre
  obtain ⟨hlib, hinv, hmode, hfresh, _⟩ := hpre
  have hok_g := gzStateLayoutOK_of_init h; have hok_x := gzFileLayoutOK_of_init h
  have hinv0 := hinv
  rcases hinv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, size, want, _, _, _, _, _, skip, _, xHave, xPos,
    f1, _, f3, _, _, _, _, _, _, f10, _, f12, f13, _, _, _, b4, b5, b6, b7, _, _, _, _, _, hsz0, hread, _⟩
  rw [hmode] at f1; cases f1
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hsat0 := gzState_to_structAt_empty h hgz_blk hpath_f
  have hsx : StructAt prog.tags m gw.gzBid 0 gzFileSchema true
      ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 xHave))).set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    ((by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl f12).2).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
  have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true (FieldVals.empty.set "skip" (.int .i64 (BitVec.ofInt 64 skip))) :=
    hsat0.withField (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10).2.2
  obtain ⟨hxp_lo, hxp_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13
  obtain ⟨hsk_lo, hsk_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10
  have hski : (BitVec.ofInt 64 skip).toInt = skip := bv64_ofInt_toInt_of_range hsk_lo hsk_hi
  have hxh_lt : xHave < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl f12
  have hxh_i := bv64_of_u32_toInt xHave hxh_lt
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  have hsz8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by rw [sizeofTy_typedef, sizeofTy_int]; rfl
  -- `n = GT_OFF(state->x.have) || (z_off64_t)state->x.have > state->skip ? (unsigned)state->skip : state->x.have;`
  let J_n : SymState → Prop := fun sN => ∃ nBv : BitVec 32, nBv.toNat ≤ xHave ∧ (nBv.toNat : Int) ≤ skip ∧
    (0 < xHave → 0 < skip → 0 < nBv.toNat) ∧ (nBv.toNat = xHave ∨ (nBv.toNat : Int) = skip) ∧
    sN = { regs := [("n", .int .u32 nBv, .int .u32), ("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy))], stack := [], mem := m, os := os }
  refine vcStmtListGen_split1 J_n (by intro _; rfl) (by intro _; rfl) ?_ ?_
  · unfold vcStmtGen; unfold vcExprDiscard; dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR
    refine vcExprR_sizeof_i32_eq_z_off64_gr hsz4 hsz8 ?_
    apply vcBranch_int_eq_zero rfl; apply vcBranch_int_eq_zero rfl
    unfold vcExprR; unfold vcExprR
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    apply vcCast_u32_to_i64 rfl
    gz_read h, hsat, "skip"
    refine vcBinary_i64_cmp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl ?_
    rw [hxh_i, hski]
    by_cases hgt : skip < (xHave : Int)
    · have hcmp_t : Sem.cmpOrd .gt (xHave : Int) skip = true := decide_eq_true hgt
      simp only [hcmp_t, ↓reduceIte]
      apply vcBranch_int_ne_zero (by decide); apply vcBranch_int_ne_zero (by decide)
      unfold vcExprR; gz_read h, hsat, "skip"
      apply vcCast_i64_to_u32' rfl
      dsimp only [RegEnv.lookup, RegEnv.set, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
      refine ⟨by decide, rfl, rfl, vcCast_u32 ⟨vst_int _, vcBindVal_u32 fun v hv => ?_⟩⟩
      have hvn : v.toNat = skip.toNat := by rw [hv]; exact bv32_skip_toNat b6 hgt hxh_lt
      obtain ⟨c1, c2, c3⟩ := gzSkipHave_n_true b6 hgt hvn
      exact ⟨v, c1, c2, c3, Or.inr (by rw [hvn]; exact Int.toNat_of_nonneg b6), rfl⟩
    · have hcmp_f : Sem.cmpOrd .gt (xHave : Int) skip = false := decide_eq_false hgt
      simp only [hcmp_f, Bool.false_eq_true, ↓reduceIte]
      apply vcBranch_int_eq_zero rfl; apply vcBranch_int_eq_zero rfl
      refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      dsimp only [RegEnv.lookup, RegEnv.set, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
      refine ⟨by decide, rfl, rfl, vcCast_u32 ⟨vst_int _, vcBindVal_u32 fun v hv => ?_⟩⟩
      have hvn : v.toNat = xHave := by rw [hv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hxh_lt
      obtain ⟨c1, c2, c3⟩ := gzSkipHave_n_false hgt hvn
      exact ⟨v, c1, c2, c3, Or.inl hvn, rfl⟩
  · rintro _ ⟨nBv, hn1, hn2, hn3, hnm, rfl⟩
    have heff0 : OSLocalEffect m m os os [(gw.gzBid, 0, 24)] (fun _ => False) (fun _ => False) (fun _ => False) :=
      OSLocalEffect.refl_mr m os _
    obtain ⟨gzBlk, hgb, hgk, hgp, hgs, hga⟩ := hgz_blk
    -- `state->x.have -= n;`
    rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide) (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) ?_
    unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    refine StructAt.vc_compound_write_match_by_mem rfl hsx (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)).1 rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
    refine vcBinary_u32_sub_gr (vcCast_u32 ⟨vst_int _, fun mK1 _ hsxK1_raw hmutK1 => ?_⟩)
    have hsub_u : BitVec.ofNat 32 xHave - nBv = BitVec.ofNat 32 (xHave - nBv.toNat) := bv32_ofNat_sub hxh_lt hn1
    have hsxK1 : StructAt prog.tags mK1 gw.gzBid 0 gzFileSchema true ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 (xHave - nBv.toNat)))).set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) := by
      rw [hsub_u] at hsxK1_raw; exact hsxK1_raw.sub_vals (by gz_sub_vals_tac)
    clear hsxK1_raw
    have heffK1 := OSLocalEffect.step_range_in heff0 hmutK1 (Option.isSome_iff_exists.mpr hsx.blk_some) (by change 0 ≤ 0 + 0; omega) (by change 0 + 0 + 4 ≤ 24; omega)
    -- `state->x.next += n;`
    let J_nx : SymState → Prop := fun sN2 => sN2.stack = [] ∧ sN2.os = os ∧
      sN2.regs = [("n", .int .u32 nBv, .int .u32), ("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy))] ∧
      OSLocalEffect m sN2.mem os os [(gw.gzBid, 0, 24)] (fun _ => False) (fun _ => False) (fun _ => False) ∧
      StructAt prog.tags sN2.mem gw.gzBid 0 gzFileSchema true ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 (xHave - nBv.toNat)))).set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) ∧
      (0 < xHave → ∀ (xOff : Nat) (ob : BlockId), xOff < 2 ^ 40 →
        readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) →
        readField? prog.tags sN2.mem (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat (xOff + nBv.toNat))))
    refine vcStmtListGen_split1 J_nx (by intro _; rfl) (by intro _; rfl) ?_ ?_
    · unfold vcStmtGen; refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide) (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) ?_
      unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
      unfold vcAssignPlaceFinish; refine ⟨hsxK1.blk_some, (fun _ hp => by cases hp), ?_⟩; dsimp only [Sem.assignOpToBin?]
      rcases Nat.eq_zero_or_pos xHave with hx0 | hxpos
      · have hn0 : nBv = 0 := by apply BitVec.eq_of_toNat_eq; have hz0 : (0 : BitVec 32).toNat = 0 := rfl; rw [hz0]; omega
        cases hrv_nx : Sem.readVal prog.tags mK1 gw.gzBid (Int64.ofInt ((0 : Int64).toInt + (8 : Nat))) (.ptr (.int .u8)) with
        | none =>
          obtain ⟨blk1, hb1, hrw1, hinb1, hal1⟩ := hsxK1.cell
          refine ⟨rfl, Or.inl rfl, rfl, rfl, ⟨.u32, by rw [hn0]; rfl⟩,
            ⟨blk1, hb1, hrw1 rfl,
              by rw [sizeofTy_ptr]; have := (inBounds_iff.mp hinb1).2; exact inBounds_iff.mpr ⟨by decide, by dsimp only [gzFileSchema] at this; change 8 + 8 ≤ blk1.size; omega⟩,
              by rw [alignofTy_ptr]; dsimp only [gzFileSchema] at hal1; unfold Mem.isAligned at hal1 ⊢
                 have h8 : (Int64.ofInt (Int64.toInt 0 + (8 : Nat))).toInt = 8 := rfl
                 rw [h8]; simp only [Int64.toInt_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
                 exact ⟨⟨by omega, by omega⟩, by omega⟩⟩,
            rfl, rfl, rfl, heffK1, hsxK1, fun hx => absurd hx (by omega)⟩
        | some oldV =>
          have hsh := readVal_ptr_shape_gr hrv_nx
          refine vcBinary_ptr_add_zero_u32_gr hn0 hsh ?_
          rcases hsh with rfl | ⟨pb, po, rfl⟩
          · apply vcCast_ptr_null; refine ⟨vst_null, ?_⟩
            obtain ⟨mK2, hwrK2, hsxK2, hmutK2⟩ := hsxK1.writeField_some (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) (v := .null) (vst_null (ty := .ptr (.int .u8)))
            rw [hwrK2]; exact ⟨rfl, rfl, rfl, OSLocalEffect.step_range_in heffK1 hmutK2 (Option.isSome_iff_exists.mpr hsxK1.blk_some) (by change 0 ≤ 0 + 8; omega) (by change 0 + 8 + 8 ≤ 24; omega),
              hsxK2.sub_vals (by gz_sub_vals_tac), fun hx => absurd hx (by omega)⟩
          · apply vcCast_ptr_ptr; refine ⟨vst_ptr _ _, ?_⟩
            obtain ⟨mK2, hwrK2, hsxK2, hmutK2⟩ := hsxK1.writeField_some (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) (v := .ptr pb po) (vst_ptr (ty := .ptr (.int .u8)) pb po)
            rw [hwrK2]; exact ⟨rfl, rfl, rfl, OSLocalEffect.step_range_in heffK1 hmutK2 (Option.isSome_iff_exists.mpr hsxK1.blk_some) (by change 0 ≤ 0 + 8; omega) (by change 0 + 8 + 8 ≤ 24; omega),
              hsxK2.sub_vals (by gz_sub_vals_tac), fun hx => absurd hx (by omega)⟩
      · have hsz_pos : 0 < size := by
          rcases Nat.eq_zero_or_pos size with h0 | hp
          · have := (hsz0 h0).2.2.2.1; omega
          · exact hp
        obtain ⟨_, _, outBidA, _, _, outBlkA, _, houtwA, _, _, _, _, _, _, _, hout_mA, _, _, hout_szA, _, _, _, _, _, _, _, hrxA⟩ := hread ⟨hsz_pos, rfl⟩
        obtain ⟨hxhA_le2s, hxn_or⟩ := hrxA rfl
        rcases hxn_or with hz | ⟨xOffA, hxnA, hxoff_le, hbytesA⟩
        · omega
        have hxoffA_lt : xOffA < 2 ^ 40 := xOff_lt_of_bound hxoff_le b5 b4
        have hxnA_1 : readField? prog.tags mK1 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBidA (Int64.ofNat xOffA)) := by
          unfold readField? at hxnA ⊢; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_next, ← h.base.prog_tags_eq] at hxnA ⊢
          simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hxnA ⊢
          rw [readVal_eq_of_memMutRange hmutK1 hsx.blk_some.choose_spec hgz_ne_err (by decide) (Or.inl (by change 0 + 0 + 4 ≤ 8; omega))]; exact hxnA
        have hrv_nx : Sem.readVal prog.tags mK1 gw.gzBid (Int64.ofInt ((0 : Int64).toInt + (8 : Nat))) (.ptr (.int .u8)) = some (.ptr outBidA (Int64.ofNat xOffA)) :=
          readVal_of_readField?_schema hok_x rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) hxnA_1
        have hout_ne_gz : outBidA ≠ gw.gzBid := by
          have h1 := (List.nodup_cons.mp hinv0.1).1
          intro heq; subst heq
          exact h1 (List.mem_append_left _ (List.mem_append_right _ (by change gw.gzBid ∈ gw.out?.toList; rw [houtwA]; exact List.Mem.head [])))
        have hout_m1 : mK1.blocks outBidA = some outBlkA := (hmutK1.2.1 outBidA hout_ne_gz).trans hout_mA
        rw [hrv_nx]; refine vcBinary_ptr_add_u8_u32_gr hout_m1 (by omega) ?_
        apply vcCast_ptr_ptr; refine ⟨vst_ptr _ _, ?_⟩
        obtain ⟨mK2, hwrK2, hsxK2, hmutK2⟩ := hsxK1.writeField_some (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) (v := .ptr outBidA (Int64.ofNat (xOffA + nBv.toNat))) (vst_ptr (ty := .ptr (.int .u8)) _ _)
        rw [hwrK2]; refine ⟨rfl, rfl, rfl, OSLocalEffect.step_range_in heffK1 hmutK2 (Option.isSome_iff_exists.mpr hsxK1.blk_some) (by change 0 ≤ 0 + 8; omega) (by change 0 + 8 + 8 ≤ 24; omega),
          hsxK2.sub_vals (by gz_sub_vals_tac), fun _ xOff ob hlt hxf => ?_⟩
        have heq := hxf.symm.trans hxnA
        simp only [Option.some.injEq, Val.ptr.injEq] at heq
        obtain ⟨rfl, hoff⟩ := heq
        have hxo := int64_ofNat_inj_small hlt hxoffA_lt hoff
        subst hxo
        exact hsxK2.readField?_eq rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
    · -- `state->x.pos += n; state->skip -= n;`
      rintro ⟨rK2, stkK2, mK2, osK2⟩ ⟨hstk2, hos2, hregs2, heffK2, hsxK2, hnextK2⟩
      dsimp only at hstk2 hos2 hregs2 heffK2 hsxK2 hnextK2; subst stkK2; subst osK2; subst rK2
      rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide) (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) ?_
      unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
      refine StructAt.vc_compound_write_match_by_mem rfl hsxK2 (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)).1 rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
      refine vcBinary_i64_u32_addsub (Or.inl rfl) rfl rfl (gz_pos_add_inRange hxp_lo hxp_hi b7 hn2) ?_
      simp only [↓reduceIte]; refine vcCast_i64 rfl ⟨vst_int _, fun mK3 _ hsxK3 hmutK3 => ?_⟩
      have heffK3 := OSLocalEffect.step_range_in heffK2 hmutK3 (Option.isSome_iff_exists.mpr hsxK2.blk_some) (by change 0 ≤ 0 + 16; omega) (by change 0 + 16 + 8 ≤ 24; omega)
      have hgz_blkK : HeapRwBlock mK3 gw.gzBid 248 8 := by
        by_cases htb : TouchesBlock [(gw.gzBid, 0, 24)] gw.gzBid
        · obtain ⟨blkK, hbK, hmK, _⟩ := heffK3.2.2.2.2.2.1 gw.gzBid gzBlk hgb hgz_ne_err (Or.inl htb) id (fun _ => rfl)
          exact ⟨blkK, hbK, hmK.2.2.2.1.trans hgk, hmK.2.2.1.trans hgp, hmK.1.symm ▸ hgs, hmK.2.1.symm ▸ hga⟩
        · exact ⟨gzBlk, (heffK3.2.2.2.2.1 gw.gzBid (Option.isSome_iff_exists.mpr ⟨gzBlk, hgb⟩) htb id id hgz_ne_err (fun _ => rfl)).trans hgb, hgk, hgp, hgs, hga⟩
      have hpathK : readField? prog.tags mK3 (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
        rw [readField?_gz_of_osLocalEffect h heffK3 hgb hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "path" = some _) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide)]; exact hpath_f
      have hskipK : readIntField? prog.tags mK3 (.ptr gw.gzBid 0) "gz_state" "skip" = some skip := by
        unfold readIntField?
        rw [readField?_gz_of_osLocalEffect h heffK3 hgb hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide)]; exact f10
      have hsatK : StructAt prog.tags mK3 gw.gzBid 0 gzStateSchema true (FieldVals.empty.set "skip" (.int .i64 (BitVec.ofInt 64 skip))) :=
        (gzState_to_structAt_empty h hgz_blkK hpathK).withField (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hskipK).2.2
      rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen
      refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) (by decide) ?_
      unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
      refine StructAt.vc_compound_write_match_by_mem rfl hsatK (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)).1 rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
      refine vcBinary_i64_u32_sub rfl rfl (gz_skip_sub_inRange hsk_lo hsk_hi hn2) ?_
      refine vcCast_i64 rfl ⟨vst_int _, fun mK4 _ hsatK4 hmutK4 => ?_⟩
      have heffFin : OSLocalEffect m mK4 os os (gzSkipHaveMr gw.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) :=
        OSLocalEffect.step_range_mem (heffK3.mono (fun _ _ ⟨r, hr, hrb, h1, h2⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨(gw.gzBid, 0, 24), .head _, hrb, h1, h2⟩)
          (fun _ ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨(gw.gzBid, 0, 24), .head _, hrb⟩) (fun _ hc => hc) (fun _ hc => hc))
          hmutK4 (Option.isSome_iff_exists.mpr hsatK.blk_some) (.tail _ (.head _)) (by change 112 ≤ 0 + 112; omega) (by change 0 + 112 + 8 ≤ 120; omega)
      have hsxK4 := hsxK3.of_memMut_disjoint hmutK4 (Or.inr (by change 0 + 24 ≤ 0 + 112; omega))
      have hhave' : readNatField? prog.tags mK4 (.ptr gw.gzBid 0) "gzFile_s" "have" = some (xHave - nBv.toNat) :=
        hsxK4.readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
      have hpos' : readIntField? prog.tags mK4 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + (nBv.toNat : Int)) :=
        hsxK4.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (gz_pos_add_toInt hxp_lo hxp_hi b7 hn2)
      have hskip' : readIntField? prog.tags mK4 (.ptr gw.gzBid 0) "gz_state" "skip" = some (skip - (nBv.toNat : Int)) :=
        hsatK4.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (gz_skip_sub_toInt hsk_lo hsk_hi hn2)
      have hnextFin : 0 < xHave → ∀ (xOff : Nat) (ob : BlockId), xOff < 2 ^ 40 →
          readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) →
          readField? prog.tags mK4 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat (xOff + nBv.toNat))) :=
        fun hx xOff ob hlt hxf => by
          rw [readField_next_of_memMutRange h hmutK4 hsatK.blk_some.choose_spec hgz_ne_err (by change 16 ≤ 0 + 112; omega),
            readField_next_of_memMutRange h hmutK3 hsxK2.blk_some.choose_spec hgz_ne_err (by change 16 ≤ 0 + 16; omega)]
          exact hnextK2 hx xOff ob hlt hxf
      dsimp only
      rw [(exitBlock_exitFn_nil _ _ _ _ _).1, (exitBlock_exitFn_nil _ _ _ _ _).2]
      exact gzrd_skipHave_finalCoh h hpre0 heffFin f12 f13 f10 hhave' hpos' hskip' hn1 hn2 hn3 hnm hnextFin

theorem gzrd_skipHavePostV_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzSkipHavePre prog gEnv m0 os0 m_clean os args)
    (hpo : GzrdSkipHavePostV prog gEnv m0 os0 m os args rv m' os') :
    ∃ mr mb a f, OSLocalEffect m m' os os' mr mb a f ∧ os'.strerrorBlk = os.strerrorBlk ∧
      (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  obtain ⟨gw, hargs, hs⟩ := hp
  obtain ⟨_, hos, _, _, ⟨hc, mr, mb, heff, hmod⟩⟩ := hpo.2 gw hargs (hslot.gzReadStepPreCore hs)
  subst hos
  refine ⟨mr, mb, _, _, heff, rfl, fun x hx => ?_⟩
  have hnotown : ∀ b ∈ gw.ownedList, b ∉ bs := fun b hb hbs => by
    obtain ⟨blk, hblk, hk, _⟩ := hc.2.2.2.2.1.owned_heap b hb
    obtain ⟨sblk, hsb, hsk⟩ := hslot.is_stack b hbs
    have h1 := (hc.2.2.2.2.2.2.2.2.2.2.2.1.2 b sblk hsb hsk).1 id
    rw [h1] at hblk; cases hblk; rw [hsk] at hk; cases hk
  have hmx := hmod x
  exact ⟨fun ht => (hmx (Or.inl ht)).elim (fun h1 => hnotown x h1 hx) (fun h2 => h2.elim (fun h3 => hnotown x h3 hx) id),
    fun hm => (hmx (Or.inr hm)).elim (fun h1 => hnotown x h1 hx) (fun h2 => h2.elim (fun h3 => hnotown x h3 hx) id)⟩

theorem gzrd_skipHavePostV_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzrdSkipHavePostV prog gEnv m0 os0 m0' os0' args rv m1 os') :
    GzrdSkipHavePostV prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  refine ⟨⟨hpo.1.1, fun gz hgz => ?_⟩, fun gwX hX hsX => ?_⟩
  · obtain ⟨a, b⟩ := hpo.1.2 gz hgz
    refine ⟨by rw [readNatField?_congr_block _ (hblks _)]; exact a, fun h' s' h1 h2 => b h' s' ?_ ?_⟩
    · rw [readNatField?_congr_block _ (hblks _)] at h1; exact h1
    · rw [readIntField?_congr_block _ (hblks _)] at h2; exact h2
  obtain ⟨hrv, hos, htight, hskd, F⟩ := hpo.2 gwX hX hsX
  refine ⟨hrv, hos, fun hi => GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) (htight hi),
    fun xh sk h1 h2 h3 h4 => ?_, F.post_ext hle hblks⟩
  obtain ⟨sk', hsk', hlt⟩ := hskd xh sk h1 h2 h3 h4
  exact ⟨sk', by rw [readIntField?_congr_block _ (hblks _)]; exact hsk', hlt⟩

theorem gzrd_skipHavePostV_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzSkipHavePre prog gEnv m0 os0 m_clean os args)
    (hpo : GzrdSkipHavePostV prog gEnv m0 os0 m os args rv m_after os') :
    GzrdSkipHavePostV prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨⟨hpo.1.1, fun gz hgz => ?_⟩, fun gw hargs hsX => ?_⟩
  · obtain ⟨gw0, hargs0, hs0⟩ := hp
    have e0 : gz = gw0.gzBid := by
      rw [hargs0] at hgz; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hgz; exact hgz.symm
    subst e0
    obtain ⟨gblk, hgb, _⟩ := hs0.2.1.owned_heap gw0.gzBid (by simp [GzWitness.ownedList])
    have hnb : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
    have hag : m.blocks gw0.gzBid = m_clean.blocks gw0.gzBid := hslot.agree _ hnb
    have hdr : (dropBlks m_after bs).blocks gw0.gzBid = m_after.blocks gw0.gzBid := dropBlks_blocks_not_mem _ _ hnb
    obtain ⟨a, b⟩ := hpo.1.2 _ hgz
    refine ⟨by rw [readNatField?_congr_block _ hdr, a, readNatField?_congr_block _ hag], fun h' s' h1 h2 => b h' s' ?_ ?_⟩
    · rw [readNatField?_congr_block _ hdr] at h1; exact h1
    · rw [readIntField?_congr_block _ hdr] at h2; exact h2
  obtain ⟨hrv, hos, htight, hskd, F⟩ := hpo.2 gw hargs (hslot.gzReadStepPreCore hsX)
  have hlib0 := hsX.1
  obtain ⟨gblk, hgb, _⟩ := hsX.2.1.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
  have hnb : gw.gzBid ∉ bs := hslot.not_mem_of_some hgb
  have hagree : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hnb
  have hdrop : (dropBlks m_after bs).blocks gw.gzBid = m_after.blocks gw.gzBid := dropBlks_blocks_not_mem _ _ hnb
  refine ⟨hrv, hos, fun hi => hslot.drop_gzStateInvBase hstk (htight (hslot.mono_gzStateInv hi)),
    fun xh sk h1 h2 h3 h4 => ?_, F.drop hslot hstk hlib0⟩
  obtain ⟨sk', hsk', hlt⟩ := hskd xh sk ((readNatField?_congr_block _ hagree).trans h1)
    ((readIntField?_congr_block _ hagree).trans h2) h3 h4
  exact ⟨sk', (readIntField?_congr_block _ hdrop).trans hsk', hlt⟩

private theorem gzrd_skip_have_params_scalar : ∀ q ∈ gzreadTU_fn_gz_skip_have.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzreadTU_fn_gz_skip_have, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl

/-- `gz_skip_have` against the coherent post (fully proved, no hypotheses). -/
noncomputable def gzrdSkipHaveSpecCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip_have
      (GzSkipHavePre prog gEnv m0 os0) (GzrdSkipHavePostV prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_osLocalEffect (gEnv := gEnv) (m0 := m0) (os0 := os0)
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzreadTU_fn_gz_skip_have
    (annotateCStmt {} gzreadTU_fn_gz_skip_have.body) _ _ h.prog_fns_gz_skip_have (erase_annotateCStmt {} _)
    gzrd_skip_have_params_scalar (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    (fun ⟨_, _, hs⟩ => hs.1) gzrd_skipHavePostV_eff gzrd_skipHavePostV_ext
    (fun hslot ⟨gw, ha, hs⟩ => ⟨gw, ha, hslot.gzReadStepPreCore hs⟩) gzrd_skipHavePostV_drop
    (gzrd_skipHave_vcFnCoh h userExt)

end Zlib.Proof.GzreadRd
