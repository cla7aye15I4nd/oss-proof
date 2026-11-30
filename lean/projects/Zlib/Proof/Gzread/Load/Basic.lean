import Zlib.Proof.Gzread.Base

/-! # `gzread.c` Leaf Helpers (`Zlib.Proof.GzreadLoad`)
Proves the frozen `FrozenCallSpec`s for the `gzread.c` leaf helpers `gz_room` and
`gz_skip_have`, plus shared `GzReadStepPre` framing lemmas. -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

/-! ## 0. Shared `GzReadStepPre` framing & small VCGen helpers -/

theorem vcBinary_i64_u32_lt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .i64 := by rfl) (ht2 : t2.intKind? = some .u32 := by rfl)
    {a : BitVec 64} {b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .lt a.toInt (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .lt (.int .i64 a) t1 (.int .u32 b) t2 K := by
  have hua : IntKind.i64.usualArith IntKind.u32 = .i64 := rfl
  have hb64 : (BitVec.ofInt 64 (b.toNat : Int)).toInt = (b.toNat : Int) := by
    have := b.isLt; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte]
  unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_toInt, hb64]
  exact ⟨trivial, hk⟩

theorem vcCast_i64_to_u32' {m : Mem} {ty : CTy} (hty : ty.unqual = .int .u32 := by rfl) {v : BitVec 64}
    {K : Val → CTy → Prop} (hk : K (.int .u32 (BitVec.ofInt 32 v.toInt)) ty) : vcCast m ty (.int .i64 v) K :=
  vcCast_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte] using hk)

theorem vcReturn_u32 {m : Mem} {ty : CTy} [hty : UnqualEq ty (.int .u32)] {v : BitVec 32}
    {onVoid : Prop} {K : Val → CTy → Prop} (hk : K (.int .u32 v) ty) :
    (if ty.isVoid = true then onVoid else vcCast m ty (.int .u32 v) K) :=
  vcReturn_int hty.eq (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true,
    ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hk)

/-! ## 1. `gz_room` (`vcFn` + `FrozenCallSpec`) -/

theorem bv64_ofInt_toInt_of_range {x : Int} (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gz_off_max_toInt : (BitVec.ofInt 64 (2 ^ 63 - 1)).toInt = 2 ^ 63 - 1 :=
  bv64_ofInt_toInt_of_range (by decide) (by decide)

theorem gz_off_max_sub_inRange {x : Int} (h0 : 0 < x) (hx : x < 2 ^ 63) :
    IntKind.i64.inRange ((BitVec.ofInt 64 (2 ^ 63 - 1)).toInt - (BitVec.ofInt 64 x).toInt) = true := by
  rw [gz_off_max_toInt, bv64_ofInt_toInt_of_range (by omega) hx]
  unfold IntKind.inRange IntKind.minVal IntKind.maxVal
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem gz_off_max_sub_toInt {x : Int} (h0 : 0 < x) (hx : x < 2 ^ 63) :
    (BitVec.ofInt 64 (2 ^ 63 - 1) - BitVec.ofInt 64 x).toInt = 2 ^ 63 - 1 - x := by
  rw [BitVec.toInt_sub, gz_off_max_toInt, bv64_ofInt_toInt_of_range (by omega) hx]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem cmpOrd_gt_true {a b : Int} (h : Sem.cmpOrd .gt a b = true) : b < a := by
  simpa [Sem.cmpOrd] using h

theorem cmpOrd_lt_true {a b : Int} (h : Sem.cmpOrd .lt a b = true) : a < b := by
  simpa [Sem.cmpOrd] using h

theorem gz_room_ret_le {x : Int} {mx : BitVec 32} (h0 : 0 < x) (hx : x < 2 ^ 63)
    (hlt : 2 ^ 63 - 1 - x < (mx.toNat : Int)) :
    (BitVec.ofInt 32 (BitVec.ofInt 64 (2 ^ 63 - 1) - BitVec.ofInt 64 x).toInt).toNat ≤ mx.toNat := by
  rw [gz_off_max_sub_toInt h0 hx, BitVec.toNat_ofInt]
  have hlt32 := mx.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

def GzRoomRet (args : List Val) (ret : Val) : Prop :=
  ∃ max r, args.tail = [.int .u32 max] ∧ ret = .int .u32 r ∧ r.toNat ≤ max.toNat

theorem gz_room_pos_then {x : Int} {mx : BitVec 32} (h0 : 0 < x) (hx : x < 2 ^ 63)
    (hlt : 2 ^ 63 - 1 - x < (mx.toNat : Int)) :
    x + ((BitVec.ofInt 32 (BitVec.ofInt 64 (2 ^ 63 - 1) - BitVec.ofInt 64 x).toInt).toNat : Int) ≤ 2 ^ 63 - 1 := by
  rw [gz_off_max_sub_toInt h0 hx, BitVec.toNat_ofInt]
  have hlt32 := mx.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem val_u32_inj {a b : BitVec 32} (h : Val.int .u32 a = Val.int .u32 b) : a = b := by cases h; rfl

theorem gz_room_pos_else {x : Int} {mx : BitVec 32}
    (hPQ : Sem.cmpOrd .gt x 0 = false ∨ Sem.cmpOrd .lt (2 ^ 63 - 1 - x) (mx.toNat : Int) = false) :
    x + (mx.toNat : Int) ≤ 2 ^ 63 - 1 := by
  have := mx.isLt
  rcases hPQ with h | h <;> simp [Sem.cmpOrd] at h <;> omega

theorem gz_room_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzreadTU_fn_gz_room
      (annotateCStmt {} gzreadTU_fn_gz_room.body) (GzRoomPre prog gEnv m0 os0)
      (GzRoomPost prog) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨gw, mx, rfl, ⟨_, hinv, _, _, _⟩, _⟩
  have hok_x := gzFileLayoutOK_of_init h
  rcases hinv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, xPos,
    _, _, _, _, _, _, _, _, _, _, _, _, f13, _⟩
  have hsat0 := gzState_to_structAt_empty h hgz_blk hpath_f
  have hsx : StructAt prog.tags m gw.gzBid 0 gzFileSchema true (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
  obtain ⟨hxp_lo, hxp_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13
  have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := bv64_ofInt_toInt_of_range hxp_lo hxp_hi
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hposq : ∀ (gb : BlockId) (xPos' : Int), some (Val.ptr gw.gzBid 0) = some (.ptr gb 0) →
      readIntField? prog.tags m (.ptr gb 0) "gzFile_s" "pos" = some xPos' → xPos' = xPos := by
    intro gb x' hgb hx'; cases hgb; rw [f13] at hx'; cases hx'; rfl
  clear hsat0 f13
  dsimp only [gzreadTU_fn_gz_room, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h; rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  rw [vcStmtListGen_cons_mk]
  refine vcStmt_if_logAnd_pure (P := Sem.cmpOrd .gt xPos 0) (Q := Sem.cmpOrd .lt (2 ^ 63 - 1 - xPos) (mx.toNat : Int))
    ?_ ?_ ?_ ?_
  · unfold vcExprR
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    unfold vcExprR
    refine vcBinary_i64_i32_cmp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl ?_
    rw [hpi]; exact ⟨rfl, rfl⟩
  · intro hP
    have hpos : 0 < xPos := cmpOrd_gt_true hP
    unfold vcExprR; unfold vcExprR
    refine vcExprR_gz_off_max ?_
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcBinary_i64_sub rfl rfl (gz_off_max_sub_inRange hpos hxp_hi) ?_
    unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    refine vcBinary_i64_u32_lt rfl rfl ?_
    rw [gz_off_max_sub_toInt hpos hxp_hi]; exact ⟨rfl, rfl⟩
  · intro hP hQ
    have hpos : 0 < xPos := cmpOrd_gt_true hP
    have hlt : 2 ^ 63 - 1 - xPos < (mx.toNat : Int) := cmpOrd_lt_true hQ
    unfold vcStmtGen; unfold vcExprR; unfold vcExprR; unfold vcExprR
    refine vcExprR_gz_off_max ?_
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcBinary_i64_sub rfl rfl (gz_off_max_sub_inRange hpos hxp_hi) ?_
    refine vcCast_i64_to_u32' rfl ?_
    refine vcReturn_u32 ?_
    dsimp only [SymState.exitFn, List.map]; rw [hfs]; unfold GzRoomPost
    refine ⟨MemUnchanged.refl m, rfl, ⟨mx, _, rfl, rfl, gz_room_ret_le hpos hxp_hi hlt⟩, fun gb r x' hgb hr hx' => ?_⟩
    obtain rfl := val_u32_inj hr; rw [hposq gb x' hgb hx']; exact gz_room_pos_then hpos hxp_hi hlt
  · intro hPQ
    dsimp only
    rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR
    dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, vcReturn_u32 ?_⟩
    dsimp only [SymState.exitFn, List.map]; rw [hfs]; unfold GzRoomPost
    refine ⟨MemUnchanged.refl m, rfl, ⟨mx, mx, rfl, rfl, Nat.le_refl _⟩, fun gb r x' hgb hr hx' => ?_⟩
    obtain rfl := val_u32_inj hr; rw [hposq gb x' hgb hx']; exact gz_room_pos_else hPQ

private theorem gz_room_params_scalar : ∀ q ∈ gzreadTU_fn_gz_room.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzreadTU_fn_gz_room, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl

noncomputable def gzRoomSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_room
      (GzRoomPre prog gEnv m0 os0) (GzRoomPost prog) :=
  FrozenCallSpec.of_vcFn_local (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzreadTU_fn_gz_room
    (annotateCStmt {} gzreadTU_fn_gz_room.body) (GzRoomPre prog gEnv m0 os0) (GzRoomPost prog)
    h.prog_fns_gz_room (erase_annotateCStmt {} _) gz_room_params_scalar (Or.inl rfl)
    (fun hle hblks ⟨hmu, hos, hr, hp⟩ =>
      ⟨⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩, hos, hr,
        fun gb r x hgb hrv hx => hp gb r x hgb hrv (by rwa [readIntField?_congr_block prog.tags (hblks gb)] at hx)⟩)
    (fun hslot ⟨gw, mx, hargs, hstep, hmx⟩ => ⟨gw, mx, hargs, hslot.gzReadStepPreCore hstep, hmx⟩)
    (fun _ _ ⟨hmu, _, _⟩ =>
      ⟨hmu.1, fun b _ _blk hb _ => (hmu.2 b).trans hb, fun b blk hb hk => ⟨blk, (hmu.2 b).trans hb, hk⟩⟩)
    (fun {_ _ m_after _ _ _ _ bs} hslot ⟨gw, _, hargs, ⟨_, ⟨_, ⟨gblk, hgb, _⟩, _⟩, _⟩, _⟩ ⟨hmu, hos, hr, hp⟩ =>
      ⟨hslot.drop_memBlocksUnchanged hmu, hos, hr, fun gb r x hgb' hrv hx => by
        subst hargs; cases hgb'
        have hnot : gw.gzBid ∉ bs := hslot.not_mem_of_some hgb
        exact hp _ r x rfl hrv (by rwa [readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem m_after bs hnot)] at hx)⟩)
    (gz_room_vcFn h userExt)

theorem gz_room_then_eq {x : Int} {mx : BitVec 32} (h0 : 0 < x) (hx : x < 2 ^ 63)
    (hlt : 2 ^ 63 - 1 - x < (mx.toNat : Int)) :
    x + ((BitVec.ofInt 32 (BitVec.ofInt 64 (2 ^ 63 - 1) - BitVec.ofInt 64 x).toInt).toNat : Int) = 2 ^ 63 - 1 := by
  rw [gz_off_max_sub_toInt h0 hx, BitVec.toNat_ofInt]
  have hlt32 := mx.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem gz_room_vcFnS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzreadTU_fn_gz_room
      (annotateCStmt {} gzreadTU_fn_gz_room.body) (GzRoomPre prog gEnv m0 os0)
      (FrozenGzRoomPost prog) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨gw, mx, rfl, ⟨_, hinv, _, _, _⟩, _⟩
  have hok_x := gzFileLayoutOK_of_init h
  rcases hinv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, xPos,
    _, _, _, _, _, _, _, _, _, _, _, _, f13, _⟩
  have hsat0 := gzState_to_structAt_empty h hgz_blk hpath_f
  have hsx : StructAt prog.tags m gw.gzBid 0 gzFileSchema true (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
  obtain ⟨hxp_lo, hxp_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13
  have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := bv64_ofInt_toInt_of_range hxp_lo hxp_hi
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hposq : ∀ (gb : BlockId) (xPos' : Int), some (Val.ptr gw.gzBid 0) = some (.ptr gb 0) →
      readIntField? prog.tags m (.ptr gb 0) "gzFile_s" "pos" = some xPos' → xPos' = xPos := by
    intro gb x' hgb hx'; cases hgb; rw [f13] at hx'; cases hx'; rfl
  clear hsat0 f13
  dsimp only [gzreadTU_fn_gz_room, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h; rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  rw [vcStmtListGen_cons_mk]
  refine vcStmt_if_logAnd_pure (P := Sem.cmpOrd .gt xPos 0) (Q := Sem.cmpOrd .lt (2 ^ 63 - 1 - xPos) (mx.toNat : Int))
    ?_ ?_ ?_ ?_
  · unfold vcExprR
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    unfold vcExprR
    refine vcBinary_i64_i32_cmp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl ?_
    rw [hpi]; exact ⟨rfl, rfl⟩
  · intro hP
    have hpos : 0 < xPos := cmpOrd_gt_true hP
    unfold vcExprR; unfold vcExprR
    refine vcExprR_gz_off_max ?_
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcBinary_i64_sub rfl rfl (gz_off_max_sub_inRange hpos hxp_hi) ?_
    unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    refine vcBinary_i64_u32_lt rfl rfl ?_
    rw [gz_off_max_sub_toInt hpos hxp_hi]; exact ⟨rfl, rfl⟩
  · intro hP hQ
    have hpos : 0 < xPos := cmpOrd_gt_true hP
    have hlt : 2 ^ 63 - 1 - xPos < (mx.toNat : Int) := cmpOrd_lt_true hQ
    unfold vcStmtGen; unfold vcExprR; unfold vcExprR; unfold vcExprR
    refine vcExprR_gz_off_max ?_
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcBinary_i64_sub rfl rfl (gz_off_max_sub_inRange hpos hxp_hi) ?_
    refine vcCast_i64_to_u32' rfl ?_
    refine vcReturn_u32 ?_
    dsimp only [SymState.exitFn, List.map]; rw [hfs]; unfold FrozenGzRoomPost GzRoomPost
    refine ⟨⟨MemUnchanged.refl m, rfl, ⟨mx, _, rfl, rfl, gz_room_ret_le hpos hxp_hi hlt⟩, fun gb r x' hgb hr hx' => ?_⟩,
      fun gb mx' r x' hargs hr hx' _ => ?_⟩
    · obtain rfl := val_u32_inj hr; rw [hposq gb x' hgb hx']; exact gz_room_pos_then hpos hxp_hi hlt
    · simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
      obtain ⟨hgb, hm⟩ := hargs
      subst hgb
      obtain rfl := val_u32_inj hr
      rw [hposq _ x' rfl hx']
      exact ⟨hpos, gz_room_then_eq hpos hxp_hi hlt⟩
  · intro hPQ
    dsimp only
    rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR
    dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, vcReturn_u32 ?_⟩
    dsimp only [SymState.exitFn, List.map]; rw [hfs]; unfold FrozenGzRoomPost GzRoomPost
    refine ⟨⟨MemUnchanged.refl m, rfl, ⟨mx, mx, rfl, rfl, Nat.le_refl _⟩, fun gb r x' hgb hr hx' => ?_⟩,
      fun gb mx' r x' hargs hr _ hlt => ?_⟩
    · obtain rfl := val_u32_inj hr; rw [hposq gb x' hgb hx']; exact gz_room_pos_else hPQ
    · simp only [List.cons.injEq, and_true] at hargs
      obtain rfl := val_u32_inj hr
      obtain rfl := val_u32_inj hargs.2
      exact absurd hlt (Nat.lt_irrefl _)

private theorem gz_room_params_scalarS : ∀ q ∈ gzreadTU_fn_gz_room.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzreadTU_fn_gz_room, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl

/-- `gz_room` against the R12 post `FrozenGzRoomPost` (the frozen form of `GzreadRd.GzRoomPostS`). -/
noncomputable def gzRoomSpecS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_room
      (GzRoomPre prog gEnv m0 os0) (FrozenGzRoomPost prog) :=
  FrozenCallSpec.of_vcFn_local (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzreadTU_fn_gz_room
    (annotateCStmt {} gzreadTU_fn_gz_room.body) (GzRoomPre prog gEnv m0 os0) (FrozenGzRoomPost prog)
    h.prog_fns_gz_room (erase_annotateCStmt {} _) gz_room_params_scalarS (Or.inl rfl)
    (fun hle hblks ⟨⟨hmu, hos, hr, hp⟩, hq⟩ =>
      ⟨⟨⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩, hos, hr,
        fun gb r x hgb hrv hx => hp gb r x hgb hrv (by rwa [readIntField?_congr_block prog.tags (hblks gb)] at hx)⟩,
        fun gb mx r x hargs hrv hx hlt => hq gb mx r x hargs hrv
          (by rwa [readIntField?_congr_block prog.tags (hblks gb)] at hx) hlt⟩)
    (fun hslot ⟨gw, mx, hargs, hstep, hmx⟩ => ⟨gw, mx, hargs, hslot.gzReadStepPreCore hstep, hmx⟩)
    (fun _ _ ⟨⟨hmu, _, _⟩, _⟩ =>
      ⟨hmu.1, fun b _ _blk hb _ => (hmu.2 b).trans hb, fun b blk hb hk => ⟨blk, (hmu.2 b).trans hb, hk⟩⟩)
    (fun {_ _ m_after _ _ _ _ bs} hslot ⟨gw, _, hargs, ⟨_, ⟨_, ⟨gblk, hgb, _⟩, _⟩, _⟩, _⟩ ⟨⟨hmu, hos, hr, hp⟩, hq⟩ =>
      ⟨⟨hslot.drop_memBlocksUnchanged hmu, hos, hr, fun gb r x hgb' hrv hx => by
        subst hargs; cases hgb'
        have hnot : gw.gzBid ∉ bs := hslot.not_mem_of_some hgb
        exact hp _ r x rfl hrv (by rwa [readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem m_after bs hnot)] at hx)⟩,
       fun gb mx r x hargs' hrv hx hlt => by
        subst hargs
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs'
        obtain ⟨rfl, hm⟩ := hargs'
        have hnot : gw.gzBid ∉ bs := hslot.not_mem_of_some hgb
        exact hq _ mx r x (by rw [hm]) hrv
          (by rwa [readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem m_after bs hnot)] at hx) hlt⟩)
    (gz_room_vcFnS h userExt)


/-! ## 2. `gz_skip_have` (invariant transport, frozen post wrappers, `vcFn`, `FrozenCallSpec`) -/

abbrev gzSkipHaveMr (gzBid : BlockId) : List (BlockId × Nat × Nat) := [(gzBid, 0, 24), (gzBid, 112, 120)]

theorem gzSkipHaveMr_mem {gzBid : BlockId} {r : BlockId × Nat × Nat} (hr : r ∈ gzSkipHaveMr gzBid) :
    r = (gzBid, 0, 24) ∨ r = (gzBid, 112, 120) := by
  simpa using hr

theorem xOff_lt_of_bound {xOff xHave sz want : Nat} (h1 : xOff + xHave ≤ 2 * sz) (h5 : sz = 0 ∨ sz = want)
    (h4 : want < 2 ^ 31) : xOff < 2 ^ 40 := by omega

theorem gzSkipHave_inv {tP : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {os : OSState} {gw : GzWitness}
    {xHave n : Nat} {xPos skip : Int}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hinv : GzStateInvBase tP true true prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (heff : OSLocalEffect m m' os os (gzSkipHaveMr gw.gzBid) (fun _ => False) (fun _ => False) (fun _ => False))
    (hhave : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHave)
    (hpos : readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos)
    (hskip : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some skip)
    (hhave' : readNatField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "have" = some (xHave - n))
    (hpos' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + (n : Int)))
    (hskip' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "skip" = some (skip - (n : Int)))
    (hn1 : n ≤ xHave) (hn2 : (n : Int) ≤ skip)
    (hnext : 0 < xHave → ∀ (xOff : Nat) (ob : BlockId), xOff < 2 ^ 40 →
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) →
      readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat (xOff + n)))) :
    GzStateInvBase tP true true prog.tags gEnv m' gw := by
  have hc := hinv
  obtain ⟨_, hgz_blk, _, _, mode, _, size, want, _, _, past, _, _, skip0, err, xHave0, xPos0,
    f1, _, f3, f4, _, _, f7, _, _, f10, f11, f12, f13, _, b2, b3, b4, b5, _, b7, b8, b9, _, hmr, _, hsz0, hread, _⟩ := hc
  rw [hmode] at f1; cases f1
  rw [hhave] at f12; cases f12
  rw [hpos] at f13; cases f13
  rw [hskip] at f10; cases f10
  obtain ⟨gzBlk, hgb, _, _, _, _⟩ := hgz_blk
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hprF := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd)
      (hd : ∀ r ∈ gzSkipHaveMr gw.gzBid, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) =>
    readField?_gz_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
  have hdisj : ∀ r ∈ gzSkipHaveMr gw.gzBid, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧
      (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by
    intro r hr; rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; decide)
  have hb9 : if tP = true then xPos + (n : Int) + ((xHave - n : Nat) : Int) ≤ 2 ^ 63 - 1
      else xPos + (n : Int) + ((xHave - n : Nat) : Int) ≤ 2 ^ 63 := by
    cases tP <;> dsimp only [ite_bool_true, ite_bool_false] at b9 ⊢ <;> omega
  have := gzStateInvBase_of_gz_mut (tP := tP) (gw := gw) (herr_rng' := b2.2) (clearMsg := false) (wantN := want) (past' := past)
      (skip' := skip - n) (err' := err) (xHaveN := xHave - n) (xPos' := xPos + n)
    h hlib hinv hfresh (heff.congr_freed fun _ => by simp) rfl
    (fun r hr => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> rfl) hdisj
    (by unfold readNatField?; rw [hprF "want" _ (by gz_schema_field_tac) (fun r hr => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; decide))]; exact f4)
    (by unfold readIntField?; rw [hprF "past" _ (by gz_schema_field_tac) (fun r hr => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; decide))]; exact f7)
    hskip'
    (by unfold readIntField?; rw [hprF "err" _ (by gz_schema_field_tac) (fun r hr => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; decide))]; exact f11)
    hhave' hpos'
    (fun _ => by
      obtain ⟨_, _, _, eof, _, _, _, he, _⟩ := hmr rfl
      exact ⟨eof, by unfold readIntField?; rw [hprF "eof" _ (by gz_schema_field_tac) (fun r hr => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; decide))]; exact he, Or.inr he⟩)
    ⟨fun r hr => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; decide), b2.1⟩
    b3 b4 (fun sz hs => by rw [f3] at hs; cases hs; exact b5)
    ⟨by omega, by omega, by omega, hb9, fun hm => by rw [hmode] at hm; cases hm⟩
    (fun hs0 => by
      rw [f3] at hs0; cases hs0
      have hx0 := (hsz0 rfl).2.2.2.1
      exact ⟨by omega, by
        unfold readNatField?
        rw [readField?_strm_of_osLocalEffect h heff hgb hgz_ne_err id (fun _ => rfl) (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
          (fun r hr _ => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; decide))]
        exact (hsz0 rfl).2.2.2.2.2.1⟩)
    (fun sz hs hpos0 _ => by
      rw [f3] at hs; cases hs
      obtain ⟨-, -, outBid, -, -, outBlk, -, houtw, -, -, -, -, -, -, -, hout_m, -, -, -, -, -, -, -, -, -, -, hrx⟩ := hread ⟨hpos0, rfl⟩
      obtain ⟨hle2, hxn⟩ := hrx rfl
      refine ⟨Or.inl (fun r hr => by rcases gzSkipHaveMr_mem hr with rfl | rfl <;> (dsimp only; decide)), by omega, ?_⟩
      rcases Nat.eq_zero_or_pos (xHave - n) with h0 | hp0
      · exact Or.inl h0
      · refine Or.inr fun ob oblk hob hoblk => ?_
        rw [houtw] at hob; cases hob; rw [hout_m] at hoblk; cases hoblk
        rcases hxn with hz | ⟨xOff, hxf, hxle, hbytes⟩
        · omega
        · exact ⟨xOff + n, hnext (by omega) xOff outBid (xOff_lt_of_bound hxle b5 b4) hxf, by omega,
            fun j hj => by simpa [Nat.add_assoc] using hbytes (n + j) (by omega)⟩)
    (fun _ _ _ hm => by rw [hmode] at hm; cases hm)
  exact this

theorem gzSkipHave_final {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    (hnext : 0 < xHave → ∀ (xOff : Nat) (ob : BlockId), xOff < 2 ^ 40 →
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) →
      readField? prog.tags m' (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat (xOff + n)))) :
    FrozenGzSkipHavePost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] .void m' os := by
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
  refine ⟨⟨rfl, rfl, gw, rfl,
    fun ht => gzSkipHave_inv h hlib hfresh ht hmode heff hhave hpos hskip hhave' hpos' hskip' hn1 hn2 hnext,
    fun xh sk hxh hsk hxp hsp => ?_, hfz.1⟩, gw, rfl, hfz⟩
  rw [hhave] at hxh; cases hxh; rw [hskip] at hsk; cases hsk
  exact ⟨skip - n, hskip', by have := hn3 hxp hsp; omega⟩

theorem gzSkipHavePost_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (_ : GzSkipHavePre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzSkipHavePost prog gEnv m0 os0 m os args rv m' os') :
    ∃ mr mb a f, OSLocalEffect m m' os os' mr mb a f ∧ os'.strerrorBlk = os.strerrorBlk ∧
      (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  obtain ⟨⟨_, hos, _⟩, gw, _, ⟨hc, mr, mb, heff, hmod⟩⟩ := hpo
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

theorem gzSkipHavePost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzSkipHavePost prog gEnv m0 os0 m0' os0' args rv m1 os') :
    FrozenGzSkipHavePost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  obtain ⟨⟨hrv, hos, gw, hargs, htight, hskd, hc⟩, gw2, hargs2, hfz⟩ := hpo
  refine ⟨⟨hrv, hos, gw, hargs, fun hi => GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) (htight hi),
    fun xh sk h1 h2 h3 h4 => ?_, hc.post_ext hle hblks⟩, gw2, hargs2, hfz.post_ext hle hblks⟩
  obtain ⟨sk', hsk', hlt⟩ := hskd xh sk h1 h2 h3 h4
  exact ⟨sk', by rw [readIntField?_congr_block _ (hblks _)]; exact hsk', hlt⟩

theorem gzSkipHavePost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzSkipHavePre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzSkipHavePost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzSkipHavePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, hargs0, hpre0⟩ := hp
  obtain ⟨⟨hrv, hos, gw, hargs, htight, hskd, hc⟩, gw2, hargs2, hfz⟩ := hpo
  have hlib0 := hpre0.1
  have hbid : gw0.gzBid = gw.gzBid := by
    have h1 := hargs0.symm.trans hargs; simp at h1; exact h1
  obtain ⟨gblk, hgb, _⟩ := hpre0.2.1.owned_heap gw0.gzBid (by simp [GzWitness.ownedList])
  have hnb : gw.gzBid ∉ bs := hbid ▸ hslot.not_mem_of_some hgb
  have hagree : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hnb
  have hdrop : (dropBlks m_after bs).blocks gw.gzBid = m_after.blocks gw.gzBid := dropBlks_blocks_not_mem _ _ hnb
  refine ⟨⟨hrv, hos, gw, hargs, fun hi => hslot.drop_gzStateInvBase hstk (htight (hslot.mono_gzStateInv hi)),
    fun xh sk h1 h2 h3 h4 => ?_, hc.drop hslot hstk hlib0⟩, gw2, hargs2, hfz.drop hslot hstk hlib0⟩
  obtain ⟨sk', hsk', hlt⟩ := hskd xh sk ((readNatField?_congr_block _ hagree).trans h1)
    ((readIntField?_congr_block _ hagree).trans h2) h3 h4
  exact ⟨sk', (readIntField?_congr_block _ hdrop).trans hsk', hlt⟩

theorem readVal_ptr_shape_gr {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {inner : CTy} {v : Val}
    (hr : Sem.readVal tags m b off (.ptr inner) = some v) : v = .null ∨ ∃ pb po, v = .ptr pb po := by
  unfold Sem.readVal at hr; simp only [CTy.unqual, bind, Option.bind, pure, Pure.pure] at hr
  cases hb : m.blocks b with | none => simp [hb] at hr | some blk =>
  simp only [hb] at hr; cases hal : Mem.isAligned blk off 8 with | false => simp [hal, guard] at hr | true =>
  simp only [hal, guard, ↓reduceIte] at hr; cases hrb : m.readBytes b off 8 with | none => simp [hrb] at hr | some bs =>
  simp only [hrb] at hr
  cases hdp : Mem.decodePtr bs with
  | none => simp [hdp] at hr
  | some dp =>
    simp only [hdp] at hr
    cases dp with
    | null => cases hr; exact Or.inl rfl
    | ptr pb poff => cases hr; exact Or.inr ⟨pb, poff, rfl⟩
    | fnPtr _ => cases hr

theorem vcBinary_u64_eq_gr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 64} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .eq (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u64 a) (.int .u64) (.int .u64 b) (.int .u64) K := by
  have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨trivial, hk⟩

theorem vcBinary_u32_sub_gr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a - b)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 a) (.int .u32) (.int .u32 b) (.int .u32) K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) - BitVec.ofInt 32 (↑b.toNat) = a - b by simp) ▸ hk

theorem vcExprR_sizeof_i32_eq_z_off64_gr {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    (hsz4 : sizeofTy prog.tags (.int .i32) = 4) (hsz8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .i32 0) (.int .i32) s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh
      (.binary .eq (.sizeOfTy (.int .i32)) (.sizeOfTy (.typedef "z_off64_t" (.int .i64)))) K := by
  unfold vcExprR; unfold vcExprR; rw [hsz4]; dsimp only; unfold vcExprR; rw [hsz8]; refine vcBinary_u64_eq_gr ?_
  dsimp only [IntKind.bits]
  have hcmp : Sem.cmpOrd .eq ((4#64).toNat : Int) ((8#64).toNat : Int) = false := by decide
  simpa only [hcmp, Bool.false_eq_true, ↓reduceIte] using hk

theorem vcBinary_ptr_add_zero_u32_gr {tags : TypeEnv} {m : Mem} {oldV : Val} {nBv : BitVec 32}
    (hn0 : nBv = 0) (hsh : oldV = .null ∨ ∃ pb po, oldV = .ptr pb po) {K : Val → CTy → Prop}
    (hk : K oldV (.ptr (.int .u8))) :
    vcBinary zlibPointerConfig tags m .add oldV (.ptr (.int .u8)) (.int .u32 nBv) (.int .u32) K := by
  subst hn0; rcases hsh with rfl | ⟨pb, po, rfl⟩ <;> exact hk

theorem vcBinary_ptr_add_u8_u32_gr {tags : TypeEnv} {m : Mem} {b : BlockId} {xOff : Nat} {nBv : BitVec 32} {blk : Block}
    (hb : m.blocks b = some blk) (hle : xOff + nBv.toNat ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofNat (xOff + nBv.toNat))) (.ptr (.int .u8))) :
    vcBinary zlibPointerConfig tags m .add (.ptr b (Int64.ofNat xOff)) (.ptr (.int .u8)) (.int .u32 nBv) (.int .u32) K := by
  change match Option.map (·, CTy.ptr (.int .u8)) (Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b (Int64.ofNat xOff)) (.int .u8) ↑nBv.toNat) with
    | some (rv, rt) => K rv rt | none => False
  unfold Sem.evalPtrAdd
  by_cases hn0 : nBv.toNat = 0
  · have hz : ((↑(0 : Nat) : Int) == 0 && true) = true := rfl
    simpa only [zlibPointerConfig, hn0, hz, ↓reduceIte, Option.map, Nat.add_zero] using hk
  · have hnz : ((↑nBv.toNat : Int) == 0 && true) = false := by simp [beq_false_of_ne (by omega : (↑nBv.toNat : Int) ≠ 0)]
    have hxo : (Int64.ofNat xOff).toInt = (xOff : Int) := by
      have hlt := Nat.lt_of_le_of_lt (by omega : xOff ≤ blk.size) blk.sizeLt
      have hlim : ptrDiffLimit = 2 ^ 63 := rfl
      change (BitVec.ofNat 64 xOff).toInt = (xOff : Int)
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hsz1 : (max 1 (sizeofTy tags (.int .u8)) : Int) = 1 := by rw [sizeofTy_int]; decide
    have hg : (0 ≤ (xOff : Int) + ↑nBv.toNat && (xOff : Int) + ↑nBv.toNat ≤ ↑blk.size) = true := by simp; omega
    have hadd : Int64.ofInt ((xOff : Int) + ↑nBv.toNat) = Int64.ofNat (xOff + nBv.toNat) := by
      have hc : (xOff : Int) + ↑nBv.toNat = ↑(xOff + nBv.toNat) := by omega
      rw [hc]; exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
    simpa only [zlibPointerConfig, hnz, Bool.false_eq_true, ↓reduceIte, hb, hxo, hsz1, Int.mul_one,
      bind, Option.bind, guard, hg, pure, Pure.pure, Option.map, hadd] using hk


theorem bv32_skip_toNat {skip : Int} {xHave : Nat} (h0 : 0 ≤ skip) (hgt : skip < (xHave : Int)) (hx : xHave < 2 ^ 32) :
    (BitVec.ofInt 32 (BitVec.ofInt 64 skip).toInt).toNat = skip.toNat := by
  rw [bv64_ofInt_toInt_of_range (by omega) (by omega), BitVec.toNat_ofInt, Int.emod_eq_of_lt h0 (by omega)]

theorem gzSkipHave_n_true {xHave : Nat} {skip : Int} {v : BitVec 32} (h0 : 0 ≤ skip) (hgt : skip < (xHave : Int))
    (hv : v.toNat = skip.toNat) : v.toNat ≤ xHave ∧ (v.toNat : Int) ≤ skip ∧ (0 < xHave → 0 < skip → 0 < v.toNat) := by
  omega

theorem gzSkipHave_n_false {xHave : Nat} {skip : Int} {v : BitVec 32} (hng : ¬ skip < (xHave : Int))
    (hv : v.toNat = xHave) : v.toNat ≤ xHave ∧ (v.toNat : Int) ≤ skip ∧ (0 < xHave → 0 < skip → 0 < v.toNat) := by
  omega

theorem bv64_of_u32_toInt (x : Nat) (hx : x < 2 ^ 32) :
    (BitVec.ofInt 64 ((BitVec.ofNat 32 x).toNat : Int)).toInt = (x : Int) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]; exact bv64_ofInt_toInt_of_range (by omega) (by omega)

theorem bv32_ofNat_sub {x : Nat} {nBv : BitVec 32} (hx : x < 2 ^ 32) (hn : nBv.toNat ≤ x) :
    BitVec.ofNat 32 x - nBv = BitVec.ofNat 32 (x - nBv.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : x - nBv.toNat < 2 ^ 32)]
  omega

theorem int64_ofNat_inj_small {a b : Nat} (ha : a < 2 ^ 40) (hb : b < 2 ^ 40) (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have h2 : (Int64.ofNat a).toInt = (Int64.ofNat b).toInt := by rw [h]
  change (BitVec.ofNat 64 a).toInt = (BitVec.ofNat 64 b).toInt at h2
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, bv64_ofInt_toInt_of_range (by omega) (by omega),
    bv64_ofInt_toInt_of_range (by omega) (by omega)] at h2
  omega

theorem gz_pos_add_inRange {xPos skip : Int} {nBv : BitVec 32} (hlo : -2 ^ 63 ≤ xPos) (hhi : xPos < 2 ^ 63)
    (h7 : xPos + skip ≤ 2 ^ 63 - 1) (hn2 : (nBv.toNat : Int) ≤ skip) :
    IntKind.i64.inRange (if BinOp.add = BinOp.add then (BitVec.ofInt 64 xPos).toInt + (nBv.toNat : Int)
      else (BitVec.ofInt 64 xPos).toInt - (nBv.toNat : Int)) = true := by
  rw [bv64_ofInt_toInt_of_range hlo hhi]
  unfold IntKind.inRange IntKind.minVal IntKind.maxVal
  simp only [↓reduceIte, IntKind.signed, IntKind.bits, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem gz_pos_add_toInt {xPos skip : Int} {nBv : BitVec 32} (hlo : -2 ^ 63 ≤ xPos) (hhi : xPos < 2 ^ 63)
    (h7 : xPos + skip ≤ 2 ^ 63 - 1) (hn2 : (nBv.toNat : Int) ≤ skip) :
    (BitVec.ofInt 64 xPos + BitVec.ofInt 64 (nBv.toNat : Int)).toInt = xPos + (nBv.toNat : Int) := by
  have := nBv.isLt
  rw [BitVec.toInt_add, bv64_ofInt_toInt_of_range hlo hhi, bv64_ofInt_toInt_of_range (by omega) (by omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gz_skip_sub_inRange {skip : Int} {nBv : BitVec 32} (hlo : -2 ^ 63 ≤ skip) (hhi : skip < 2 ^ 63)
    (hn2 : (nBv.toNat : Int) ≤ skip) :
    IntKind.i64.inRange ((BitVec.ofInt 64 skip).toInt - (nBv.toNat : Int)) = true := by
  rw [bv64_ofInt_toInt_of_range hlo hhi]
  unfold IntKind.inRange IntKind.minVal IntKind.maxVal
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem gz_skip_sub_toInt {skip : Int} {nBv : BitVec 32} (hlo : -2 ^ 63 ≤ skip) (hhi : skip < 2 ^ 63)
    (hn2 : (nBv.toNat : Int) ≤ skip) :
    (BitVec.ofInt 64 skip - BitVec.ofInt 64 (nBv.toNat : Int)).toInt = skip - (nBv.toNat : Int) := by
  have := nBv.isLt
  rw [BitVec.toInt_sub, bv64_ofInt_toInt_of_range hlo hhi, bv64_ofInt_toInt_of_range (by omega) (by omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)


theorem readField_next_of_memMutRange {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat} {blk : Block}
    (hmut : MemMutRange m m' b lo hi) (hb : m.blocks b = some blk) (hne : b ≠ os.errnoBlk) (hlo : 16 ≤ lo) :
    readField? prog.tags m' (.ptr b 0) "gzFile_s" "next" = readField? prog.tags m (.ptr b 0) "gzFile_s" "next" := by
  unfold readField?; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_next, ← h.base.prog_tags_eq]
  simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
  rw [readVal_eq_of_memMutRange hmut hb hne (by decide) (Or.inr (by rw [sizeofTy_ptr]; change 8 + 8 ≤ lo; omega))]

theorem exitBlock_exitFn_nil (r : RegEnv) (m : Mem) (os : OSState) (a b : Nat) :
    (({ regs := r, stack := [], mem := m, os := os } : SymState).exitBlock a b).exitFn = m ∧
    (({ regs := r, stack := [], mem := m, os := os } : SymState).exitBlock a b).os = os := by
  cases m; simp [SymState.exitBlock, SymState.exitFn, Mem.freeStack]

theorem gz_skip_have_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzreadTU_fn_gz_skip_have
      (annotateCStmt {} gzreadTU_fn_gz_skip_have.body) (GzSkipHavePre prog gEnv m0 os0)
      (FrozenGzSkipHavePost prog gEnv m0 os0) := by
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
    (0 < xHave → 0 < skip → 0 < nBv.toNat) ∧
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
      exact ⟨v, c1, c2, c3, rfl⟩
    · have hcmp_f : Sem.cmpOrd .gt (xHave : Int) skip = false := decide_eq_false hgt
      simp only [hcmp_f, Bool.false_eq_true, ↓reduceIte]
      apply vcBranch_int_eq_zero rfl; apply vcBranch_int_eq_zero rfl
      refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      dsimp only [RegEnv.lookup, RegEnv.set, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
      refine ⟨by decide, rfl, rfl, vcCast_u32 ⟨vst_int _, vcBindVal_u32 fun v hv => ?_⟩⟩
      have hvn : v.toNat = xHave := by rw [hv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hxh_lt
      obtain ⟨c1, c2, c3⟩ := gzSkipHave_n_false hgt hvn
      exact ⟨v, c1, c2, c3, rfl⟩
  · rintro _ ⟨nBv, hn1, hn2, hn3, rfl⟩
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
      exact gzSkipHave_final h hpre0 heffFin f12 f13 f10 hhave' hpos' hskip' hn1 hn2 hn3 hnextFin

private theorem gz_skip_have_params_scalar : ∀ q ∈ gzreadTU_fn_gz_skip_have.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzreadTU_fn_gz_skip_have, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl

noncomputable def gzSkipHaveSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip_have
      (GzSkipHavePre prog gEnv m0 os0) (FrozenGzSkipHavePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_osLocalEffect (gEnv := gEnv) (m0 := m0) (os0 := os0)
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzreadTU_fn_gz_skip_have
    (annotateCStmt {} gzreadTU_fn_gz_skip_have.body) _ _ h.prog_fns_gz_skip_have (erase_annotateCStmt {} _)
    gz_skip_have_params_scalar (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    (fun ⟨_, _, hs⟩ => hs.1) gzSkipHavePost_eff gzSkipHavePost_ext
    (fun hslot ⟨gw, ha, hs⟩ => ⟨gw, ha, hslot.gzReadStepPreCore hs⟩) gzSkipHavePost_drop
    (gz_skip_have_vcFn h userExt)

end Zlib.Proof
