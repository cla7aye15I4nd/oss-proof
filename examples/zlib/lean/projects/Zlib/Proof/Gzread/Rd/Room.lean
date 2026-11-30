import Zlib.Proof.Gzread.Load.Basic

/-! # `gz_room` with a stronger post (`Zlib.Proof.GzreadRdRoom`)

`GzRoomPostS` = the frozen `GzRoomPost` plus: a result below `max` happens only for `x.pos > 0`, and then
`x.pos + r = GZ_OFF_MAX` (the patched `gz_room` returns `GZ_OFF_MAX - x.pos` only under `x.pos > 0`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def GzRoomPostS (prog : Prog) (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) :
    Prop :=
  GzRoomPost prog m os args ret m' os' ∧
  ∀ (gb : BlockId) (mx r : BitVec 32) (xPos : Int), args = [.ptr gb 0, .int .u32 mx] → ret = .int .u32 r →
    readIntField? prog.tags m' (.ptr gb 0) "gzFile_s" "pos" = some xPos → r.toNat < mx.toNat →
    0 < xPos ∧ xPos + (r.toNat : Int) = 2 ^ 63 - 1

theorem gzrd_room_then_eq {x : Int} {mx : BitVec 32} (h0 : 0 < x) (hx : x < 2 ^ 63)
    (hlt : 2 ^ 63 - 1 - x < (mx.toNat : Int)) :
    x + ((BitVec.ofInt 32 (BitVec.ofInt 64 (2 ^ 63 - 1) - BitVec.ofInt 64 x).toInt).toNat : Int) = 2 ^ 63 - 1 := by
  rw [gz_off_max_sub_toInt h0 hx, BitVec.toNat_ofInt]
  have hlt32 := mx.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem gzrd_room_vcFnS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzreadTU_fn_gz_room
      (annotateCStmt {} gzreadTU_fn_gz_room.body) (GzRoomPre prog gEnv m0 os0)
      (GzRoomPostS prog) := by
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
    dsimp only [SymState.exitFn, List.map]; rw [hfs]; unfold GzRoomPostS GzRoomPost
    refine ⟨⟨MemUnchanged.refl m, rfl, ⟨mx, _, rfl, rfl, gz_room_ret_le hpos hxp_hi hlt⟩, fun gb r x' hgb hr hx' => ?_⟩,
      fun gb mx' r x' hargs hr hx' _ => ?_⟩
    · obtain rfl := val_u32_inj hr; rw [hposq gb x' hgb hx']; exact gz_room_pos_then hpos hxp_hi hlt
    · simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
      obtain ⟨hgb, hm⟩ := hargs
      subst hgb
      obtain rfl := val_u32_inj hr
      rw [hposq _ x' rfl hx']
      exact ⟨hpos, gzrd_room_then_eq hpos hxp_hi hlt⟩
  · intro hPQ
    dsimp only
    rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR
    dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, vcReturn_u32 ?_⟩
    dsimp only [SymState.exitFn, List.map]; rw [hfs]; unfold GzRoomPostS GzRoomPost
    refine ⟨⟨MemUnchanged.refl m, rfl, ⟨mx, mx, rfl, rfl, Nat.le_refl _⟩, fun gb r x' hgb hr hx' => ?_⟩,
      fun gb mx' r x' hargs hr _ hlt => ?_⟩
    · obtain rfl := val_u32_inj hr; rw [hposq gb x' hgb hx']; exact gz_room_pos_else hPQ
    · simp only [List.cons.injEq, and_true] at hargs
      obtain rfl := val_u32_inj hr
      obtain rfl := val_u32_inj hargs.2
      exact absurd hlt (Nat.lt_irrefl _)

private theorem gzrd_room_params_scalar : ∀ q ∈ gzreadTU_fn_gz_room.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzreadTU_fn_gz_room, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl

/-- `gz_room` against the stronger post `GzRoomPostS`. -/
noncomputable def gzrdRoomSpecS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_room
      (GzRoomPre prog gEnv m0 os0) (GzRoomPostS prog) :=
  FrozenCallSpec.of_vcFn_local (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) gzreadTU_fn_gz_room
    (annotateCStmt {} gzreadTU_fn_gz_room.body) (GzRoomPre prog gEnv m0 os0) (GzRoomPostS prog)
    h.prog_fns_gz_room (erase_annotateCStmt {} _) gzrd_room_params_scalar (Or.inl rfl)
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
    (gzrd_room_vcFnS h userExt)

theorem gzrd_roomPostS_frozen {prog : Prog} {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem}
    {os' : OSState} (h : GzRoomPostS prog m os args ret m' os') : GzRoomPost prog m os args ret m' os' := h.1

end Zlib.Proof
