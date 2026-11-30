import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf4
import Zlib.Proof.Gzwrite.Api.Putc6

/-! # `gzvprintf`, segment 6 (`Zlib.Proof.GzwriteApiVprintf5`)

`if (strm->avail_in == 0) strm->next_in = state->in;` at a rest point (`gzwa_vp_seg6`): afterwards
`next_in = in + o` with `o + avail_in ≤ size` (from the rest point; `o = avail_in = 0` on the reset branch).
Continuation `GzwaVprintfTail7HypC`: `next = …; next[state->size - 1] = 0; len = vsnprintf(…); …`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_vp_readField_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 32 ∧ readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨hlt, hrv⟩ := readVal_u32_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hlt, ?_⟩
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => unfold readNatField? at hrn; rw [hrf] at hrn; cases hrn
  | some v => rw [readVal_of_readField?_schema hok hty hf hrf] at hrv; rw [hrv]

private theorem gzwa_vp_sARF {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

/-- Named continuation: `gzvprintf` from `next = (char *)(state->in + (strm->next_in - state->in) + strm->avail_in);`
on, with `next_in = in + o`, `o + avail_in ≤ size`. -/
def GzwaVprintfTail7HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m1 : Mem) (os1 : OSState)
    (gw1 : GzWitness) (ib : BlockId) (sz o a : Nat),
    GzStateInv prog.tags gEnv m gw → SafeFmtString m fmtPtr →
    DisjointFrom fmtPtr (fun b => b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m1 os1 gw1 → gw1.in? = some ib →
    readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
    readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a →
    readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
    o + a ≤ sz →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsR gw.gzBid fmtPtr (.int .i32 0), stack := [], mem := m1, os := os1 }
      (gzwaVprintfTail.drop 7)

theorem gzwa_vp_seg6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    (H7 : GzwaVprintfTail7HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail6HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m5 os5 gw5 hinv hfmt hdj F5 hsz5 hsk5 hrest5 hk
  obtain ⟨size, f3, hpos⟩ := hsz5
  have hb5 : gw5.gzBid = gw.gzBid := F5.1.2.2.2.1
  have hinv5 := F5.1.2.2.2.2.2.1
  have hmode5 := F5.1.2.2.2.2.2.2.1
  have f3g : readNatField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "size" = some size := by rw [hb5]; exact f3
  have hok_g := gzStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  obtain ⟨inBid, inBlk, hinw, hinb, h2sz, nI, aI, hni, hav, _⟩ := gzww_inClause_of_inv hinv5 hmode5 f3g hpos
  obtain ⟨ib', inBlk', hinw', _, _, hin1⟩ := gzww_in_field hinv5 hmode5 f3g hpos
  rw [hinw] at hinw'; cases hinw'
  rw [hb5] at hni hav hin1
  have hmode5' : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 := by
    rw [← hb5]; exact hmode5
  have hcl := hrest5 size f3 hpos hmode5' inBid hin1 nI aI hni hav
  have hgzb := hinv5.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := id hinv5
  rw [hb5] at hgzb hpath_f
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hzS := (by
    have := gzState_strm_member (gzState_to_structAt_empty h hgzb hpath_f) hok_s; rw [h136] at this; exact this :
    StructAt prog.tags m5 gw.gzBid 136 zStreamSchema true FieldVals.empty)
  have hrfA := gzwa_vp_readField_u32 hok_s rfl (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) rfl hav
  have haI_nat : (BitVec.ofNat 32 aI).toNat = aI := Nat.mod_eq_of_lt hrfA.1
  dsimp only [gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_s (x := "strm") (stTag := "z_stream_s")
    (pty := gzwStrmTy) (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl (by decide) (by decide) rfl rfl rfl
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (by decide) hrfA.2 ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit0_eq_c haI_nat rfl (fun ha0 => ?_) (fun ha0 => ?_)
  · subst ha0
    have hsatIn := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin1)
    rw [vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_strmVar h (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
      rfl rfl (by decide) ?_
    gz_read h, hsatIn, "in"
    refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := _, mem := m5, os := os5 }) hzS
      (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)).1 rfl rfl
      (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_ptr_ptr ⟨Or.inr ⟨inBid, 0, rfl⟩, fun m1 _ hz1 hmut1 => ?_⟩
    have hmut : MemMutRange m5 m1 gw5.gzBid 136 144 := by
      have e : (Int64.toInt 136).toNat = 136 := by decide
      simp only [e] at hmut1; rw [hb5]; exact hmut1
    have hni1 : readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr inBid 0) :=
      gzwa_vp_sARF hz1 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
    obtain ⟨_, _, _, hS'⟩ := gzww_strm_store h (c' := false) F5 f3g hpos hmut (by decide) (by decide)
      (fun hcc => by cases hcc)
    have hav1 : readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
      unfold readNatField? at hav ⊢; rw [← hb5, hS' "avail_in" _ (by gz_schema_field_tac) (Or.inr (by decide)),
        hb5]; exact hav
    obtain ⟨F1, hG1, _, _⟩ := gzww_strm_store h (c' := true) F5 f3g hpos hmut (by decide) (by decide)
      (fun _ ib' blk hib' _ => by
        rw [hinw] at hib'; cases hib'
        exact ⟨.ptr inBid 0, 0, by rw [hb5]; exact hni1, by rw [hb5]; exact hav1,
          Or.inl ⟨rfl, Or.inr ⟨0, Nat.zero_le _, rfl⟩⟩⟩)
    have hsz1 : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some size := by
      unfold readNatField? at f3g ⊢; rw [← hb5, hG1 "size" _ (by gz_schema_field_tac) (by decide)]; exact f3g
    have hin1' : readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr inBid 0) := by
      rw [← hb5, hG1 "in" _ (by gz_schema_field_tac) (by decide), hb5]; exact hin1
    have hsk1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by
      unfold readIntField? at hsk5 ⊢; rw [← hb5, hG1 "skip" _ (by gz_schema_field_tac) (by decide), hb5]; exact hsk5
    exact H7 m os gw fmtPtr k m1 os5 gw5 inBid size 0 0 hinv hfmt hdj F1 hinw hsz1 hpos hin1' hav1 hni1
      (Nat.zero_le _) hsk1 hk
  · rcases hcl with ⟨h0, _⟩ | ⟨o, hno, hoa⟩
    · exact absurd h0 ha0
    exact H7 m os gw fmtPtr k m5 os5 gw5 inBid size o aI hinv hfmt hdj F5 hinw f3 hpos hin1 hav (by rw [hni, hno])
      hoa hsk5 hk

end Zlib.Proof.GzwriteApi
