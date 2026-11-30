import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf10

/-! # `gzvprintf`, segments 12–13 (`Zlib.Proof.GzwriteApiVprintf11`)

`strm->avail_in += (unsigned)len; state->x.pos += len;` after a successful `vsnprintf` (`gzwa_vp_seg12`):
`size < 2 ^ 31` (invariant), so `avail_in + len < 2 ^ 32`; the bytes `[o, o + avail_in + len)` are initialised
(the old input clause plus `vsnprintf`'s output), and `x.pos + len ≤ GZ_OFF_MAX` (segment 11).
Continuation `GzwaVprintfTail14HypC`: `ret = gz_vacate(state); …`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

/-- Statement `n` of the `gzvprintf` body. -/
def gzwaVpStmt (n : Nat) : AnnStmt :=
  match gzwaVprintfTail.drop n with
  | s :: _ => s
  | [] => .returnStmt none

theorem gzwa_vp_split12 :
    gzwaVprintfTail.drop 12 = gzwaVpStmt 12 :: gzwaVpStmt 13 :: gzwaVpStmt 14 :: gzwaVprintfTail.drop 15 := by
  dsimp only [gzwaVpStmt, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]

theorem gzwa_vp_split14 : gzwaVprintfTail.drop 14 = gzwaVpStmt 14 :: gzwaVprintfTail.drop 15 := by
  dsimp only [gzwaVpStmt, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]

private theorem gzwa_ofNat_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have := congrArg Int64.toInt h
  rw [int64_ofNat_toInt_dw ha, int64_ofNat_toInt_dw hb] at this
  omega

private theorem gzwa_toNat_of_pos {r : BitVec 32} (hr0 : 0 < r.toInt) : (r.toNat : Int) = r.toInt := by
  have hlt := r.isLt
  rw [BitVec.toInt_eq_toNat_cond] at hr0 ⊢
  by_cases hc : 2 * r.toNat < 2 ^ 32
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte] at hr0; omega

private theorem gzwa_vp_sARF11 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

/-- `size < 2 ^ 31` (`size = want < 2 ^ 31`). -/
theorem gzwa_size_lt31 {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) : sz < 2 ^ 31 := by
  rcases h with ⟨_, _, _, _, mode, _, size, want, _, _, _, _, _, _, _, _, _,
    _, _, f3, f4, _, _, _, _, _, _, _, _, _, _, _, b3, b4, b5, _⟩
  rw [hsz] at f3; cases f3
  rcases b5 with h0 | h0
  · exact absurd h0 (Nat.pos_iff_ne_zero.mp hpos)
  · rw [h0]; exact b4

theorem gzwa_vcBinary_i64_add_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {p : BitVec 64} {r : BitVec 32}
    {t1 : CTy} (ht1 : t1.intKind? = some .i64) (hr : IntKind.i64.inRange (p.toInt + r.toInt) = true)
    {K : Val → CTy → Prop} (hk : K (.int .i64 (p + BitVec.ofInt 64 r.toInt)) (.int .i64)) :
    vcBinary cfg tags m .add (.int .i64 p) t1 (.int .i32 r) (.int .i32) K := by
  have hua : IntKind.i64.usualArith IntKind.i32 = .i64 := rfl
  have hb : (BitVec.ofInt 64 r.toInt).toInt = r.toInt := by
    rw [BitVec.toInt_ofInt]
    have h1 := @BitVec.toInt_lt 32 r; have h2 := @BitVec.le_toInt 32 r
    exact Int.bmod_eq_of_le (by simp at h2 ⊢; omega) (by simp at h1 ⊢; omega)
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt, hb]
  exact ⟨fun _ => hr, hk⟩

/-- Named continuation: `gzvprintf` from `ret = gz_vacate(state);` on, after `avail_in += len; x.pos += len`. -/
def GzwaVprintfTail14HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m4 : Mem) (os2 : OSState)
    (gw2 : GzWitness) (ib : BlockId) (sz o a : Nat) (r : BitVec 32) (xPos : Int),
    GzStateInv prog.tags gEnv m gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os2 gw2 → gw2.in? = some ib →
    readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    readField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
    readNatField? prog.tags m4 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some (a + r.toNat) →
    readField? prog.tags m4 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
    o + a ≤ sz →
    readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    0 < r.toInt → r.toInt < sz →
    readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + r.toInt) → 0 ≤ xPos →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsL gw.gzBid fmtPtr (.ptr ib (Int64.ofNat (o + a))) r, stack := [], mem := m4, os := os2 }
      (gzwaVprintfTail.drop 14)

/-- Statement 12, `strm->avail_in += (unsigned)len;`, over an abstract continuation. -/
theorem gzwa_vp_s12 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {r : BitVec 32} {k : ContPost}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {ib : BlockId} {blk2 : Block} {sz o a : Nat} {t : AnnStmt}
    {T : List AnnStmt}
    (F2 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2) (hb2' : gw2.gzBid = gw.gzBid)
    (hinw : gw2.in? = some ib) (hb2 : m2.blocks ib = some blk2)
    (hbytes : ∀ j < sz, ∃ u : UInt8, blk2.bytes (o + a + j) = .byte u)
    (hsz : readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hav : readNatField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a)
    (hni : readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)))
    (hoa : o + a ≤ sz) (hr0 : 0 < r.toInt) (hrs : r.toInt < sz)
    (H : ∀ m3, FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os2 gw2 →
      readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some (a + r.toNat) →
      readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
      (∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
        readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld) →
      (∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
        readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" fld) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
        { regs := gzwaVprintfRegsL gw.gzBid fmtPtr nx r, stack := [], mem := m3, os := os2 } (t :: T)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsL gw.gzBid fmtPtr nx r, stack := [], mem := m2, os := os2 } (gzwaVpStmt 12 :: t :: T) := by
  have hok_s := zStreamLayoutOK_of_init h
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hinv2 := F2.1.2.2.2.2.2.1
  have hmode2 := F2.1.2.2.2.2.2.2.1
  have hsz31 : sz < 2 ^ 31 := gzwa_size_lt31 hinv2 (by rw [hb2']; exact hsz) hpos
  have hrn : (r.toNat : Int) = r.toInt := gzwa_toNat_of_pos hr0
  have hac : a + r.toNat < 2 ^ 32 := by omega
  have hgzb := hinv2.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := id hinv2
  rw [hb2'] at hgzb hpath_f
  have hsat := gzState_to_structAt_empty h hgzb hpath_f
  have hzA := (by
    have := gzState_strm_member hsat hok_s; rw [h136] at this; exact this :
    StructAt prog.tags m2 gw.gzBid 136 zStreamSchema true FieldVals.empty).withField gzww_field_avail
    (readVal_u32_of_readNatField?_schema hok_s rfl gzww_field_avail rfl hav).2
  have hav_lt := (readVal_u32_of_readNatField?_schema hok_s rfl gzww_field_avail rfl hav).1
  -- the input clause at `m2`: bytes `[o, o + a)`
  obtain ⟨ib', inBlk, hinw', hib', _, hcl⟩ := gzww_inClause_of_inv hinv2 hmode2 (by rw [hb2']; exact hsz) hpos
  rw [hinw] at hinw'; cases hinw'
  rw [hb2] at hib'; cases hib'
  have hold : ∀ j < a, ∃ u : UInt8, blk2.bytes (o + j) = .byte u := by
    obtain ⟨nI, aI, hn1, ha1, hc⟩ := hcl
    rw [hb2'] at hn1 ha1
    rw [hni] at hn1; cases hn1
    rw [hav] at ha1; cases ha1
    rcases hc with ⟨h0, _⟩ | ⟨o', ho', ho'a, hby⟩
    · intro j hj; omega
    · have e : o' = o := gzwa_ofNat_inj (by omega) (by omega)
        (by simp only [Val.ptr.injEq, true_and] at ho'; exact ho'.symm)
      subst e; exact hby
  rw [vcStmtListGen_cons_mk]
  dsimp only [gzwaVpStmt, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_strmVar h gzww_field_avail rfl rfl (by decide) ?_
  rw [vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_int rfl ?_
  rw [show Sem.ofIntCast IntKind.u32 (valIntNum IntKind.i32 r) = Val.int IntKind.u32 (BitVec.ofInt 32 r.toInt) from rfl,
    BitVec.ofInt_toInt]
  refine StructAt.vc_compound_write_match_at (fd := gzwwAvailFd) (off := 136) rfl hzA gzww_field_avail rfl rfl
    (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
  refine gzww_vcBinary_u32_add rfl rfl ?_
  refine gzww_vcCast_u32_u32 rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m3 _ hz3 hmut3 => ?_⟩
  have hmut : MemMutRange m2 m3 gw2.gzBid 144 148 := by
    have e : (Int64.toInt 136).toNat = 136 := by decide
    simp only [e] at hmut3; rw [hb2']; exact hmut3
  have hav3 : readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some (a + r.toNat) := by
    unfold readNatField?
    rw [gzwa_vp_sARF11 hz3 rfl gzww_field_avail (by vc_field_vals_tac)]
    show some (BitVec.ofNat 32 a + r).toNat = some (a + r.toNat)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav_lt]
    congr 1; exact Nat.mod_eq_of_lt hac
  have hsz' : readNatField? prog.tags m2 (.ptr gw2.gzBid 0) "gz_state" "size" = some sz := by rw [hb2']; exact hsz
  obtain ⟨_, _, _, hS3'⟩ := gzww_strm_store h (c' := false) F2 hsz' hpos hmut (by decide) (by decide)
    (fun hc => by cases hc)
  have hni3 : readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) := by
    rw [← hb2', hS3' "next_in" _ (by gz_schema_field_tac) (Or.inl (by decide)), hb2']; exact hni
  obtain ⟨F3, hG3, hX3, _⟩ := gzww_strm_store h (c' := true) F2 hsz' hpos hmut (by decide) (by decide)
    (fun _ ib' blk hib' hb => by
      rw [hinw] at hib'; cases hib'
      rw [hb2] at hb; cases hb
      refine ⟨_, _, by rw [hb2']; exact hni3, by rw [hb2']; exact hav3, Or.inr ⟨o, rfl, by omega, fun j hj => ?_⟩⟩
      rcases Nat.lt_or_ge j a with hja | hja
      · exact hold j hja
      · obtain ⟨u, hu⟩ := hbytes (j - a) (by omega)
        exact ⟨u, by rw [show o + j = o + a + (j - a) by omega]; exact hu⟩)
  rw [hb2'] at hG3 hX3
  exact H m3 F3 hav3 hni3 hG3 hX3

/-- Statement 13, `state->x.pos += len;`, over an abstract continuation. -/
theorem gzwa_vp_s13 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr nx : Val} {r : BitVec 32} {k : ContPost}
    {m3 : Mem} {os2 : OSState} {gw2 : GzWitness} {sz : Nat} {xPos : Int} {t : AnnStmt} {T : List AnnStmt}
    (F3 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os2 gw2) (hb2' : gw2.gzBid = gw.gzBid)
    (hsz : readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hsk : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0)
    (hp3 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos) (hx0 : 0 ≤ xPos)
    (hr0 : 0 < r.toInt) (hle : r.toInt ≤ 2 ^ 63 - 1 - xPos)
    (H : ∀ m4, FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os2 gw2 →
      readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + r.toInt) →
      (∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off →
        readField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld) →
      (∀ fld fd, zStreamSchema.field? fld = some fd →
        readField? prog.tags m4 (.ptr gw.gzBid 136) "z_stream_s" fld =
          readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
        { regs := gzwaVprintfRegsL gw.gzBid fmtPtr nx r, stack := [], mem := m4, os := os2 } (t :: T)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsL gw.gzBid fmtPtr nx r, stack := [], mem := m3, os := os2 } (gzwaVpStmt 13 :: t :: T) := by
  have hok_x := gzFileLayoutOK_of_init h
  have hinv3 := F3.1.2.2.2.2.2.1
  have hmode3 := F3.1.2.2.2.2.2.2.1
  have hgzb3 := hinv3.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath3⟩, _⟩ := id hinv3
  rw [hb2'] at hgzb3 hpath3
  have hsx : StructAt prog.tags m3 gw.gzBid 0 gzFileSchema true
      (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    (by simpa using gzState_x_member (gzState_to_structAt_empty h hgzb3 hpath3) hok_x :
      StructAt prog.tags m3 gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hp3).2.2
  have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hrb : (BitVec.ofInt 64 r.toInt).toInt = r.toInt := by
    rw [BitVec.toInt_ofInt]
    have h1 := @BitVec.toInt_lt 32 r; have h2 := @BitVec.le_toInt 32 r
    exact Int.bmod_eq_of_le (by simp at h2 ⊢; omega) (by simp at h1 ⊢; omega)
  rw [vcStmtListGen_cons_mk]
  dsimp only [gzwaVpStmt, gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzwwXPosFd) h rfl List.not_mem_nil gzww_field_x_pos rfl ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_compound_write_match_at (fd := gzwwXPosFd) (off := 0) rfl hsx gzww_field_x_pos rfl rfl
    (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
  refine gzwa_vcBinary_i64_add_i32 rfl (by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    rw [hpi]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega) ?_
  refine vcCast_int rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m4 _ hs4 hmut4 => ?_⟩
  have e0 : (Int64.toInt 0).toNat = 0 := by decide
  rw [e0] at hmut4
  have hp4 : readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + r.toInt) := by
    unfold readIntField?
    rw [gzwa_vp_sARF11 hs4 rfl gzww_field_x_pos (by vc_field_vals_tac)]
    simp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte, IntKind.bits, BitVec.ofInt_toInt]
    show some (BitVec.ofInt 64 xPos + BitVec.ofInt 64 r.toInt).toInt = some (xPos + r.toInt)
    rw [BitVec.toInt_add, hpi, hrb, Int.bmod_eq_of_le (by omega) (by omega)]
  have hsz' : readNatField? prog.tags m3 (.ptr gw2.gzBid 0) "gz_state" "size" = some sz := by rw [hb2']; exact hsz
  obtain ⟨ib, inBlk, hinw, hib, _, hcl⟩ := gzww_inClause_of_inv hinv3 hmode3 hsz' hpos
  obtain ⟨F4, hG4, hS4⟩ := gzww_pos_store h (c' := true) F3 hsz' hpos (by rw [hb2']; exact hmut4)
    (by rw [hb2']; exact hsk) (by rw [hb2']; exact hp3) (by rw [hb2']; exact hp4) (by omega) (by omega)
    (fun _ ib' blk hib' hb => by
      rw [hinw] at hib'; cases hib'; rw [hib] at hb; cases hb; exact hcl)
  rw [hb2'] at hG4 hS4
  exact H m4 F4 hp4 hG4 hS4

theorem gzwa_vp_seg12 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    (H14 : GzwaVprintfTail14HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail12HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m2 os2 gw2 ib blk2 sz o a r xPos hinv F2 hinw hb2 _ hbytes hsz hpos hin hav hni hoa hsk
    hr0 hrs hxp hx0 hle hk
  have hb2' : gw2.gzBid = gw.gzBid := F2.1.2.2.2.1
  have H := H14 m os gw fmtPtr k
  clear H14
  rw [gzwa_vp_split12]
  refine gzwa_vp_s12 h F2 hb2' hinw hb2 hbytes hsz hpos hav hni hoa hr0 hrs (fun m3 F3 hav3 hni3 hG3 hX3 => ?_)
  have hsz3 : readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hsz ⊢; rw [hG3 "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz
  have hsk3 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by
    unfold readIntField? at hsk ⊢; rw [hG3 "skip" _ (by gz_schema_field_tac) (by decide)]; exact hsk
  have hin3 : readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
    rw [hG3 "in" _ (by gz_schema_field_tac) (by decide)]; exact hin
  have hp3 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos := by
    unfold readIntField? at hxp ⊢; rw [hX3 "pos" (Or.inr (Or.inr rfl))]; exact hxp
  refine gzwa_vp_s13 h F3 hb2' hsz3 hpos hsk3 hp3 hx0 hr0 hle (fun m4 F4 hp4 hG4 hS4 => ?_)
  rw [← gzwa_vp_split14]
  refine H m4 os2 gw2 ib sz o a r xPos hinv F4 hinw ?_ hpos ?_ ?_ ?_ hoa ?_ hr0 hrs hp4 hx0 hk
  · unfold readNatField? at hsz3 ⊢; rw [hG4 "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz3
  · rw [hG4 "in" _ (by gz_schema_field_tac) (by decide)]; exact hin3
  · unfold readNatField? at hav3 ⊢; rw [hS4 "avail_in" _ gzww_field_avail]; exact hav3
  · rw [hS4 "next_in" _ (by gz_schema_field_tac)]; exact hni3
  · unfold readIntField? at hsk3 ⊢; rw [hG4 "skip" _ (by gz_schema_field_tac) (by decide)]; exact hsk3

end Zlib.Proof.GzwriteApi
