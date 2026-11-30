import Zlib.Proof.Gzread.Dc.ErrStep

/-! # `gz_decomp` (4): the `gz_error` breaks (`Zlib.Proof.GzreadDcErrExit`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
    (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
  (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

/-- The tail after `gz_error(state, ev, msg); break;` at an exit state. -/
theorem gzd_tail_after_err {strict : Bool} {m : Mem} {os : OSState} {gwE : GzWitness} {had : Nat} {ob : BlockId}
    {ooff : Int64} {n : Nat} (hE : GzdEntry prog gEnv m0 os0 m os gwE had ob ooff)
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {aout2 : Nat}
    (hX : GzdExitSt prog gEnv m0 os0 m os gwE had ob ooff m2 os2 gw2 aout2)
    (hhow2 : readIntField? prog.tags m2 (.ptr gwE.gzBid 0) "gz_state" "how" = some 2)
    {mS : Mem} (hro : ROExt m2 mS) {ev : BitVec 32} (hev : ev.toInt ≠ 0) (hevr : -5 ≤ ev.toInt ∧ ev.toInt ≤ 0) {sb : BlockId} {rv : Val}
    {m'' : Mem} {os'' : OSState}
    (hpo : GzErrorCorePost prog gEnv m0 os0 mS os2 [.ptr gw2.gzBid 0, .int .i32 ev, .ptr sb 0] rv m'' os'')
    {r : BitVec 32} (hP0 : r.toInt = 0 → had - aout2 = 0 → GzdEofCl prog.tags gwE.gzBid m2) (hr1 : r.toInt ≠ 1) :
    GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
      ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 r) m'' os'') := by
  obtain ⟨S2, F2, hao, hle, hno, hrd, hpor, hdj, hsz, hhave, hpos, hskip, hout, hin, hb1, hb2⟩ := hX
  have hX0 : GzdExitSt prog gEnv m0 os0 m os gwE had ob ooff m2 os2 gw2 aout2 :=
    ⟨S2, F2, hao, hle, hno, hrd, hpor, hdj, hsz, hhave, hpos, hskip, hout, hin, hb1, hb2⟩
  have hg2 : gw2.gzBid = gwE.gzBid := F2.1.2.2.1
  obtain ⟨gw3, hos, F, hposE, hhaveE, hGS, hZS, hGF, hblk, hgz, hpa, hin3, hout3, hst3, hnm⟩ :=
    gzd_gzError_step h S2 hro hev hevr hpo
  subst hos
  rw [hg2] at hGS hZS hGF hblk hposE hhaveE
  have hown : ∀ b ∈ gwE.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hE.1.2.1.owned_heap b hb; rw [h1]; rfl
  obtain ⟨_, _, oblk, hope, hoblk, _⟩ := hE.2.2.2.2.2.2.2.1
  simp only [Val.ptr.injEq] at hope
  obtain ⟨rfl, rfl⟩ := hope
  obtain ⟨oblk2, hob2, _⟩ := hpor.1 oblk hoblk
  have hkb : m''.blocks ob = m2.blocks ob :=
    hblk ob (fun e => hdj (Or.inl (e.trans hg2.symm))) (fun e => hdj (Or.inr (Or.inr (Or.inl e))))
      (fun e => hdj (Or.inr (Or.inr (Or.inr (Or.inl e))))) (by rw [hob2]; rfl)
  have hZ : ∀ fld, fld ∈ (["avail_out", "next_out", "avail_in"] : List String) →
      readField? prog.tags m'' (.ptr gwE.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m2 (.ptr gwE.gzBid 136) "z_stream_s" fld := fun fld hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hZS _ _ (by gz_schema_field_tac)
    · exact hZS _ _ (by gz_schema_field_tac)
    · exact hZS _ _ (by gz_schema_field_tac)
  have hG : ∀ fld, fld ∈ (["size", "skip", "how", "eof"] : List String) →
      readField? prog.tags m'' (.ptr gwE.gzBid 0) "gz_state" fld =
        readField? prog.tags m2 (.ptr gwE.gzBid 0) "gz_state" fld := fun fld hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hGS _ _ (by gz_schema_field_tac) (by decide)
    · exact hGS _ _ (by gz_schema_field_tac) (by decide)
    · exact hGS _ _ (by gz_schema_field_tac) (by decide)
    · exact hGS _ _ (by gz_schema_field_tac) (by decide)
  have hX3 : GzdExitSt prog gEnv m0 os0 m os gwE had ob ooff m'' os'' gw3 aout2 := by
    refine ⟨gzd_pre_of_post F.1, gzd_stepPost_mono (fun b hb => by rcases hb with hb | hb; exact hb; exact hb.elim)
      (gzd_stepPost_trans hown F2 F), (gzd_readNat_congr (hZ "avail_out" (by simp))).trans hao, hle,
      (hZ "next_out" (by simp)).trans hno, ?_, gzd_por_congr hkb hpor, ?_,
      (gzd_readNat_congr (hG "size" (by simp))).trans hsz, by rw [hgz.trans hg2] at hhaveE; exact hhaveE.trans hhave,
      by rw [hgz.trans hg2] at hposE; exact hposE.trans hpos,
      (gzd_readInt_congr (hG "skip" (by simp))).trans hskip, hout3.trans hout, hin3.trans hin, hb1, hb2⟩
    · rcases hrd with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (gzd_readable_congr hkb h0)
    · rintro (e | e | e | e | e | e | e)
      · exact hdj (Or.inl (e.trans hgz))
      · exact hdj (Or.inr (Or.inl (e.trans hpa)))
      · have := hnm ob e; rw [hob2] at this; cases this
      · exact hdj (Or.inr (Or.inr (Or.inr (Or.inl e))))
      · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hin3 ▸ e)))))))
      · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hst3 ▸ e)))))))
  have hhow3 : readIntField? prog.tags m'' (.ptr gwE.gzBid 0) "gz_state" "how" = some 2 := by
    rw [gzd_readInt_congr (hG "how" (by simp))]; exact hhow2
  exact gzd_tail_of _ h (gzd_tailObl_exit h userExt A Inf hE hX3 ⟨2, hhow3, Or.inr rfl⟩
    (fun h0 hk => Or.inl (gzd_eofCl_congr (hG "eof" (by simp)) (hZ "avail_in" (by simp)) (hP0 h0 hk)))
    (fun h1 => absurd h1 hr1))

end

end Zlib.Proof.GzreadDc

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
    (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
  (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

/-- The last remaining obligations: the data-error `gz_error(…, strm->msg)` break and the `junk == 1` trailer. -/
structure GzdRestJ (strict : Bool) : Prop where
  infl : ∀ m os (gwE : GzWitness) had ob ooff n mC osC gwC aoutC ainC,
    GzdEntry prog gEnv m0 os0 m os gwE had ob ooff → GzdState prog gEnv m0 os0 m os gwE had ob ooff mC osC gwC aoutC →
    readNatField? prog.tags mC (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some ainC → 0 < ainC →
    (strict = true → osC.readBudget.isSome = true) →
    ∀ r m' os', GzrInflatePostL prog gEnv m0 os0 mC osC [.ptr gwE.gzBid 136, .int .i32 (BitVec.ofInt 32 0)]
        (.int .i32 r) m' os' →
      ∀ mD gwD aoutD, (mD = m' ∨ (MemMutRange m' mD gwE.gzBid 68 72 ∧
          readIntField? prog.tags mD (.ptr gwE.gzBid 0) "gz_state" "junk" = some 0)) →
        GzdExitSt prog gEnv m0 os0 m os gwE had ob ooff mD osC gwD aoutD →
        readIntField? prog.tags mD (.ptr gwE.gzBid 0) "gz_state" "how" = some 2 →
        (r.toInt = -3 → ∀ mb, readField? prog.tags mD (.ptr gwE.gzBid gzdZ) "z_stream_s" "msg" = some (.ptr mb 0) →
          (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).cE.pre mD osC
            [.ptr gwE.gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr mb 0] ∧
          ∀ rv m'' os'', (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).cE.post mD osC
            [.ptr gwE.gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr mb 0] rv m'' os'' →
            GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
              ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 r) m'' os'')) ∧
        (r.toInt = -3 → ∀ zvals, StructAt prog.tags mD gwE.gzBid gzdZ zStreamSchema true zvals →
          GzdJunkK prog mD gwE.gzBid zvals fun m3 =>
            GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
              ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 (BitVec.ofInt 32 0)) m3 osC))

theorem gzd_restN_of {strict : Bool} (R : GzdRestJ h userExt A Inf strict) : GzdRestN h userExt A Inf strict where
  eofErr := fun m os gwE had ob ooff n m1 os1 gw1 aout hE hS r gw2 m2 os2 W F hr ha _ hsz sb hle base rv m'' os'' hpo => by
    obtain ⟨hX, hhow⟩ := gzd_exitSt_avail hE hS W F
    have hg1 : gw1.gzBid = gwE.gzBid := hS.2.1.1.2.2.1
    have hg2 : gw2.gzBid = gwE.gzBid := hX.2.1.1.2.2.1
    have hr0 : r.toInt = 0 := by rcases W.1 with e | e; exact e; exact absurd e hr
    obtain ⟨sz, hsz0, _⟩ := hE.2.1
    have hsz1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz := by
      rw [hg1, hS.2.2.2.2.2.2.2.2.2.2.1]; exact hsz0
    obtain ⟨a0, _, _, _, _, ha0, _⟩ := gzd_readsB h hS.1 hsz1 (by omega)
    obtain ⟨c1, _⟩ := W.2.2.2.2.2.2.2.2.2.1 hr0 a0 0 ha0 (by rw [hg2]; exact ha)
    obtain ⟨eof', he1, he2⟩ := c1 rfl
    rw [hg2] at he1
    have hro := (gzd_strAlloc gzd_lits_ok.1.1 gzd_lits_ok.1.2 (base := base) hle hsz).1
    rw [← hg2] at hpo
    exact gzd_tail_after_err h userExt A Inf hE hX hhow hro (by decide) (by decide) hpo
      (fun _ _ => ⟨⟨eof', he1, he2⟩, ha⟩) (by decide)
  infl := fun m os gwE had ob ooff n mC osC gwC aoutC ainC hE hS hai hpos hb r m' os' hL mD gwD aoutD hmD hX hhow hfin =>
    { err := fun k str hks hrn hr1 hsz sb hle base rv m'' os'' hpo => by
        have hlit : (∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0) ∧
            (str.toUTF8[str.utf8ByteSize]?).getD 0 = 0 := by
          rcases hks with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact gzd_lits_ok.2.1
          · exact gzd_lits_ok.2.2.1
          · exact gzd_lits_ok.2.2.2
        have hro := (gzd_strAlloc hlit.1 hlit.2 (base := base) hle hsz).1
        have hev : (BitVec.ofInt 32 (-k)).toInt ≠ 0 := by
          rcases hks with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        have hevr : -5 ≤ (BitVec.ofInt 32 (-k)).toInt ∧ (BitVec.ofInt 32 (-k)).toInt ≤ 0 := by
          rcases hks with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        exact gzd_tail_after_err h userExt A Inf hE hX hhow hro hev hevr hpo (fun h0 => absurd h0 hrn) hr1
      msg := (R.infl m os gwE had ob ooff n mC osC gwC aoutC ainC hE hS hai hpos hb r m' os' hL mD gwD aoutD hmD hX hhow).1
      junk := (R.infl m os gwE had ob ooff n mC osC gwC aoutC ainC hE hS hai hpos hb r m' os' hL mD gwD aoutD hmD hX hhow).2
      fin := hfin }

/-- `gz_decomp` against the coherent post, modulo `hErrRange` and `GzdRestJ`. -/
noncomputable def gzdDecompSpecCohJ (hErr : GzdErrRange prog gEnv m0 os0)
    (RS : GzdRestJ h userExt A Inf false) (RT : GzdRestJ h userExt A Inf true) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecCohN h userExt A Inf hErr (gzd_restN_of h userExt A Inf RS) (gzd_restN_of h userExt A Inf RT)

end

end Zlib.Proof.GzreadDc
