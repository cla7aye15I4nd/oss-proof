import Zlib.Proof.Gzwrite.Wr.Store
import Zlib.Proof.Gzwrite.Wr.SmallP

/-! # `gz_write`, large-write branch, statements 2-4 (`Zlib.Proof.GzwriteWrLargeB`)

`state->strm.next_in = (z_const Bytef *)buf;`, the `do … while (len)` loop (rule `gzww_large_loop`, head relation
`GzwwLargeP`), and `state->strm.next_in = state->in;` (restores `checkWriteIn`: `avail_in = 0`).
`gzww_large_s2 hl1 HBL : GzwwLargeS2Hyp`; remaining: `HBL : GzwwLargeBodyHyp` (one loop iteration). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem gzww_structAt_readField {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

/-- Head relation of the large-write loop (loop entry `(mm, osm)` = after `next_in = buf`). -/
def GzwwLargeP (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : GzwwHeadRel :=
  fun gz b0 put mm osm b l m os =>
    b = b0 ∧ l.toNat ≤ put.toNat ∧
    (∃ sz, readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz ∧ 0 < sz) ∧
    readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some 0 ∧
    (∃ p, readIntField? prog.tags m (.ptr gz 0) "gzFile_s" "pos" = some p ∧ 0 ≤ p ∧
      (l.toNat : Int) ≤ 2 ^ 63 - 1 - p) ∧
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0 ∧
    (∃ (bb : BlockId) (off : Int64), b0 = .ptr bb off ∧ 0 ≤ off.toInt ∧ off.toInt + (put.toNat : Int) < 2 ^ 63 ∧
      readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in" =
        some (.ptr bb (Int64.ofInt (off.toInt + ((put.toNat - l.toNat : Nat) : Int)))) ∧
      Readable m (.ptr bb (Int64.ofInt (off.toInt + ((put.toNat - l.toNat : Nat) : Int)))) l.toNat) ∧
    ∀ gwM : GzWitness, gwM.gzBid = gz → GzWriteStepPreCore false prog gEnv m0 os0 mm osm gwM →
      ∃ gw' : GzWitness, gw'.gzBid = gz ∧ FrozenGzWriteStepPostCore false prog gEnv m0 os0 mm osm gwM m os gw' ∧
        DisjointFrom b0 (fun x => x ∈ gw'.ownedList ∨ x = os.errnoBlk ∨ os.strerrorBlk = some x)

/-- One iteration of the large-write loop (the remaining obligation of the large branch). -/
def GzwwLargeBodyHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (L : Nat → Option LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64) (roomV : Val)
    (m6 : Mem) (os6 : OSState) (gw6 : GzWitness),
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m6 os6 gw6 →
    ∀ (k : ContPost), k.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn →
    ∀ l rt mm oss, GzwwLargeP prog gEnv m0 os0 gw.gzBid bufPtr len m6 os6 bufPtr l mm oss →
    ∀ kk : ContPost, kk.onReturn = k.onReturn →
      (∀ l' rt' m' os', GzwwLargeP prog gEnv m0 os0 gw.gzBid bufPtr len m6 os6 bufPtr l' m' os' →
        (l' ≠ 0 → l'.toNat < l.toNat) →
        kk.normal { regs := gzwwRegs gw.gzBid bufPtr l' len roomV rt', stack := [], mem := m', os := os' }) →
      vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) kk
        { regs := gzwwRegs gw.gzBid bufPtr l len roomV rt, stack := [], mem := mm, os := oss } (gzwwLargeBody L)

/-- `state->strm.next_in = state->in;` after the loop, and the join. -/
theorem gzww_large_exit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} (L : Nat → Option LoopAnn)
    {m : Mem} {os : OSState} {gw : GzWitness} {bufPtr : Val} {len : BitVec 64} {roomV rt : Val}
    {mL : Mem} {osL : OSState} {gwL : GzWitness} {sz : Nat}
    (FL : FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw mL osL gwL)
    (hsz : readNatField? prog.tags mL (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hav : readNatField? prog.tags mL (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    {kk : ContPost} (hJ : ∀ s, GzwwJoin prog gEnv m0 os0 m os gw len s → kk.normal s) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) kk
      { regs := gzwwRegs gw.gzBid bufPtr 0 len roomV rt, stack := [], mem := mL, os := osL }
      ((gzwwLargeList L).drop 3) := by
  have hbL : gwL.gzBid = gw.gzBid := FL.1.2.2.2.1
  have hinvL := FL.1.2.2.2.2.2.1
  have hmodeL := FL.1.2.2.2.2.2.2.1
  have hszL : readNatField? prog.tags mL (.ptr gwL.gzBid 0) "gz_state" "size" = some sz := by rw [hbL]; exact hsz
  obtain ⟨ib, inBlk, hinw, hin_m, _, hin1⟩ := gzww_in_field hinvL hmodeL hszL hpos
  rw [hbL] at hin1
  have hgzb := hinvL.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := hinvL
  rw [hbL] at hpath_f hgzb
  have hok_g := gzStateLayoutOK_of_init h
  have hsat := (gzState_to_structAt_empty h hgzb hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) (by
      unfold readField? at hin1
      rw [hok_g.fieldLayout?_some (by rfl) (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)] at hin1
      exact hin1)
  have hz : StructAt prog.tags mL gw.gzBid 136 zStreamSchema true FieldVals.empty := by
    have hS := gzState_to_structAt_empty h hgzb hpath_f
    have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
    have := gzState_strm_member hS (zStreamLayoutOK_of_init h); rw [h136] at this; exact this
  unfold gzwwLargeList gzwwLarge
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
    rfl rfl (by decide) ?_
  gz_read h, hsat, "in"
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := mL, os := osL }) hz
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_ptr_ptr ⟨Or.inr ⟨ib, 0, rfl⟩, fun m7 _ hz7 hmut7 => ?_⟩
  have hmut : MemMutRange mL m7 gwL.gzBid 136 144 := by
    have e : (Int64.toInt 136).toNat = 136 := by decide
    rw [hbL]; simp only [e] at hmut7; exact hmut7
  have hni7 : readField? prog.tags m7 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0) :=
    gzww_structAt_readField hz7 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
  obtain ⟨_, _, _, hS'⟩ := gzww_strm_store h (c' := false) FL hszL hpos hmut (by decide) (by decide)
    (fun hc => by cases hc)
  obtain ⟨Ff, hGf, _, _⟩ := gzww_strm_store h (c' := true) FL hszL hpos hmut (by decide) (by decide)
    (fun _ ib' blk hib' _ => by
      rw [hinw] at hib'; cases hib'
      refine ⟨.ptr ib 0, 0, by rw [hbL]; exact hni7, ?_, Or.inl ⟨rfl, Or.inr ⟨0, by omega, rfl⟩⟩⟩
      unfold readNatField? at hav ⊢
      rw [hS' "avail_in" _ (by gz_schema_field_tac) (Or.inr (by decide))]
      rw [hbL]; exact hav)
  have hav7 : readNatField? prog.tags m7 (.ptr gwL.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    unfold readNatField? at hav ⊢
    rw [hS' "avail_in" _ (by gz_schema_field_tac) (Or.inr (by decide))]
    rw [hbL]; exact hav
  have hsz7 : readNatField? prog.tags m7 (.ptr gwL.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hszL ⊢; rw [hGf "size" _ (by gz_schema_field_tac) (by decide)]; exact hszL
  have hin7 : readField? prog.tags m7 (.ptr gwL.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
    rw [hGf "in" _ (by gz_schema_field_tac) (by decide), hbL]; exact hin1
  have hrest7 : GzWriteRest prog.tags m7 gw.gzBid := by
    rw [← hbL]
    exact gzww_rest_of_vals hsz7 hin7 (by rw [hbL]; exact hni7) hav7 (Or.inl ⟨rfl, Or.inr ⟨0, Nat.zero_le _, rfl⟩⟩)
  exact hJ _ ⟨rfl, gwL, bufPtr, 0, roomV, rt, rfl, Ff, fun _ => hrest7⟩

theorem gzww_large_s2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} (L : Nat → Option LoopAnn)
    (hl1 : L 1 = some (gzwwLargeAnn (GzwwLargeP prog gEnv m0 os0)))
    (HBL : GzwwLargeBodyHyp prog gEnv m0 os0 contracts L) :
    GzwwLargeS2Hyp prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len roomV m5 os5 gw5 sz xPos hpre hlen hstep F5 hsz5 hpos hle hsk5 hp5 hx0 hroom hav5
    kk hkr hkn
  obtain ⟨⟨gwE, bE, lE, hargs, hsE, hrd, hdis⟩, _⟩ := hpre
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hgE, rfl, hlE⟩ := hargs
  cases hlE
  have hgw : gwE = gw := gzww_gw_unique hsE.2.1 hstep.2.1 hgE.symm hsE.2.2.1
  subst hgw
  have hrdm : Readable m bufPtr len.toNat :=
    hrd.resolve_left (fun h0 => hlen (BitVec.eq_of_toNat_eq (by simpa using h0)))
  have hrd0 := hrdm
  obtain ⟨bb, off, blk0, rfl, _, hin0, _⟩ := hrd0
  have hoffb : 0 ≤ off.toInt ∧ off.toInt + (len.toNat : Int) < 2 ^ 63 := by
    have := block_size_lt_2_63 blk0
    unfold Mem.inBounds at hin0; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin0; omega
  have hb5 : gw5.gzBid = gwE.gzBid := F5.1.2.2.2.1
  have hinv5 := F5.1.2.2.2.2.2.1
  have hgzb := hinv5.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := hinv5
  rw [hb5] at hpath_f hgzb
  have hz : StructAt prog.tags m5 gwE.gzBid 136 zStreamSchema true FieldVals.empty := by
    have hS := gzState_to_structAt_empty h hgzb hpath_f
    have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
    have := gzState_strm_member hS (zStreamLayoutOK_of_init h); rw [h136] at this; exact this
  have hsz5' : readNatField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "size" = some sz := by rw [hb5]; exact hsz5
  unfold gzwwLargeTail gzwwLargeList gzwwLarge
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_ptr_ptr ?_
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m5, os := os5 }) hz
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_ptr_ptr ⟨Or.inr ⟨bb, off, rfl⟩, fun m6 _ hz6 hmut6 => ?_⟩
  have hmut : MemMutRange m5 m6 gw5.gzBid 136 144 := by
    have e : (Int64.toInt 136).toNat = 136 := by decide
    rw [hb5]; simp only [e] at hmut6; exact hmut6
  have hni6 : readField? prog.tags m6 (.ptr gwE.gzBid 136) "z_stream_s" "next_in" = some (.ptr bb off) :=
    gzww_structAt_readField hz6 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
  obtain ⟨F6, hG6, hX6, hS6⟩ := gzww_strm_store h (c' := false) F5 hsz5' hpos hmut (by decide) (by decide)
    (fun hc => by cases hc)
  rw [hb5] at hG6 hX6 hS6
  have hsz6 : readNatField? prog.tags m6 (.ptr gwE.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hsz5 ⊢; rw [hG6 "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz5
  have hsk6 : readIntField? prog.tags m6 (.ptr gwE.gzBid 0) "gz_state" "skip" = some 0 := by
    unfold readIntField? at hsk5 ⊢; rw [hG6 "skip" _ (by gz_schema_field_tac) (by decide)]; exact hsk5
  have hp6 : readIntField? prog.tags m6 (.ptr gwE.gzBid 0) "gzFile_s" "pos" = some xPos := by
    unfold readIntField? at hp5 ⊢; rw [hX6 "pos" (Or.inr (Or.inr rfl))]; exact hp5
  have hav6 : readNatField? prog.tags m6 (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    unfold readNatField? at hav5 ⊢; rw [hS6 "avail_in" _ (by gz_schema_field_tac) (Or.inr (by decide))]; exact hav5
  obtain ⟨hrd6, hdis6⟩ := gzww_buf_frame F6.1 hrdm hdis
  have hoff : Int64.ofInt (off.toInt + ((len.toNat - len.toNat : Nat) : Int)) = off := by
    simp [Int64.ofInt_toInt]
  have hpre6 := gzww_pre_of_post F6.1
  dsimp only
  refine gzww_large_loop (gz := gwE.gzBid) hl1 ?_
    (fun l rt mm oss hP kk' hkk' hn => HBL m os gwE (.ptr bb off) len roomV m6 os5 gw5 hstep F6 kk hkr l rt mm oss
      hP kk' hkk' hn)
    (fun rt m' os' hP => ?_)
  · refine ⟨rfl, Nat.le_refl _, ⟨sz, hsz6, hpos⟩, hsk6, ⟨xPos, hp6, hx0, hroom⟩, hav6,
      ⟨bb, off, rfl, hoffb.1, hoffb.2, by rw [hoff]; exact hni6, by rw [hoff]; exact hrd6⟩, fun gwM hgM hpM => ?_⟩
    have e : gwM = gw5 := gzww_gw_unique hpM.2.1 F6.1.2.2.2.2.2.1 (hgM.trans hb5.symm) hpM.2.2.1
    subst e
    exact ⟨gwM, hgM, gzw_frozenStep_refl hpM, hdis6⟩
  · obtain ⟨_, _, ⟨sz', hsz', hpos'⟩, _, _, havL, _, hW⟩ := hP
    obtain ⟨gwL, _, FL, _⟩ := hW gw5 hb5 hpre6
    exact gzww_large_exit h L (gzw_frozenStepPost_trans F6 FL) hsz' hpos' havL hkn

end Zlib.Proof.GzwriteWr
