import Zlib.Proof.Gzread.Dc.BackJ
import Zlib.Proof.Gzread.Dc.OblB

/-! # `gz_decomp`: the loop-head obligation from the exit obligations (`Zlib.Proof.GzreadDcOblA`) -/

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

/-- The remaining (exit) obligations of the `gz_decomp` loop in one mode: every way of leaving the loop other
than the `Z_OK` back edge, stated at the state where it happens. -/
structure GzdExits (strict : Bool) : Prop where
  fail : ∀ m os (gwE : GzWitness) had ob ooff n m1 os1 gw1 aout,
    GzdEntry prog gEnv m0 os0 m os gwE had ob ooff → GzdState prog gEnv m0 os0 m os gwE had ob ooff m1 os1 gw1 aout →
    ∀ r gw2 m2 os2, GzrAvailPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2 →
      FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os2 gw2 → r.toInt = -1 →
      ∀ e, readIntField? prog.tags m2 (.ptr gwE.gzBid 0) "gz_state" "err" = some e →
      GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
        ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 (BitVec.ofInt 32 e)) m2 os2)
  eof : ∀ m os (gwE : GzWitness) had ob ooff n m1 os1 gw1 aout,
    GzdEntry prog gEnv m0 os0 m os gwE had ob ooff → GzdState prog gEnv m0 os0 m os gwE had ob ooff m1 os1 gw1 aout →
    ∀ r gw2 m2 os2, GzrAvailPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2 →
      FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os2 gw2 → r.toInt ≠ -1 →
      readNatField? prog.tags m2 (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some 0 →
      (∀ ag, readIntField? prog.tags m2 (.ptr gwE.gzBid 0) "gz_state" "again" = some ag → ag ≠ 0 →
        GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
          ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 0) m2 os2)) ∧
      (readIntField? prog.tags m2 (.ptr gwE.gzBid 0) "gz_state" "again" = some 0 →
        ∀ (hsz : gzdEofStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m2.nextBlock ≤ sb) (base : UInt64)
          rv m'' os'', GzErrorCorePost prog gEnv m0 os0 (allocAt m2 sb hle (gzdEofStr.utf8ByteSize + 1) 1 .ro .global
            base (fun i => .byte ((gzdEofStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os2
            [.ptr gwE.gzBid 0, .int .i32 (BitVec.ofInt 32 (-5)), .ptr sb 0] rv m'' os'' →
          GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
            ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 0) m'' os''))
  infl : ∀ m os (gwE : GzWitness) had ob ooff n mC osC gwC aoutC ainC,
    GzdEntry prog gEnv m0 os0 m os gwE had ob ooff → GzdState prog gEnv m0 os0 m os gwE had ob ooff mC osC gwC aoutC →
    readNatField? prog.tags mC (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some ainC → 0 < ainC →
    (strict = true → osC.readBudget.isSome = true) →
    ∀ r m' os', GzrInflatePostL prog gEnv m0 os0 mC osC [.ptr gwE.gzBid 136, .int .i32 (BitVec.ofInt 32 0)]
        (.int .i32 r) m' os' →
      (r.toInt ≠ 0 → GzdOblJ (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n) r m' os') ∧
      (r.toInt = 0 → readNatField? prog.tags m' (.ptr gwE.gzBid 136) "z_stream_s" "avail_out" = some 0 →
        ∀ m'', MemMutRange m' m'' gwE.gzBid 68 72 →
          readIntField? prog.tags m'' (.ptr gwE.gzBid 0) "gz_state" "junk" = some 0 →
          GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
            ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 r) m'' os'))

/-- `GzdOblC` at a call state satisfying the loop-head state, from the `infl` exits. -/
theorem gzd_oblC_state {strict : Bool} (EX : GzdExits h userExt A Inf strict)
    {m : Mem} {os : OSState} {gwE : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64} {n : Nat}
    (hE : GzdEntry prog gEnv m0 os0 m os gwE had ob ooff)
    {mC : Mem} {osC : OSState} {gwC : GzWitness} {aoutC ainC : Nat}
    (hSC : GzdState prog gEnv m0 os0 m os gwE had ob ooff mC osC gwC aoutC)
    (hainC : readNatField? prog.tags mC (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some ainC) (hpos : 0 < ainC)
    (hb : strict = true → osC.readBudget.isSome = true)
    (hM : strict = true → ∃ rb, osC.readBudget = some rb ∧ gzrDecompMeas rb aoutC ainC ≤ n) :
    GzdOblC (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n) mC osC := by
  have hSC0 := hSC
  obtain ⟨S, F, hao, hao0, _, hno, _, hwr, _, hdj, hsz, _, _, _, _, _, _, _, _, _⟩ := hSC
  have hg : gwC.gzBid = gwE.gzBid := F.1.2.2.1
  obtain ⟨sz, hsz0, _⟩ := hE.2.1
  rw [← hg]
  rw [← hg] at hainC hao hno hsz
  refine gzd_oblC_of h userExt A Inf hb S (by rw [hsz]; rw [hg]; exact hsz0) (by omega) hainC hpos hno hao hao0 hwr hdj
    fun r m' os' hL => ?_
  have hL' := hL
  rw [hg] at hL'
  have J := gzd_oblJ_back h userExt A Inf hE hSC0 (by rw [← hg]; exact hainC) hM hL'
    (fun hr => (EX.infl m os gwE had ob ooff n mC osC gwC aoutC ainC hE hSC0 (by rw [← hg]; exact hainC) hpos hb r m' os'
      hL').1 hr)
    (fun hr ha => (EX.infl m os gwE had ob ooff n mC osC gwC aoutC ainC hE hSC0 (by rw [← hg]; exact hainC) hpos hb r m' os'
      hL').2 hr ha)
  rw [← hg] at J
  exact J

/-- `GzdOblA` at the loop head from the loop-head state and the exits. -/
theorem gzd_oblA_main {strict : Bool} (EX : GzdExits h userExt A Inf strict)
    {m : Mem} {os : OSState} {gwE : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64} {n : Nat}
    (hE : GzdEntry prog gEnv m0 os0 m os gwE had ob ooff)
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {aout : Nat}
    (hS : GzdState prog gEnv m0 os0 m os gwE had ob ooff m1 os1 gw1 aout)
    (hb : strict = true → os1.readBudget.isSome = true)
    (hN : strict = true → ∀ rb a1, os1.readBudget = some rb →
      readNatField? prog.tags m1 (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some a1 → n = gzrDecompMeas rb aout a1) :
    GzdOblA (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n) m1 os1 := by
  have hS0 := hS
  obtain ⟨S1, F1, hao, hao0, _, _, _, _, _, _, hsz, hhow, _, _, _, _, _, _, _, _⟩ := hS
  have hg1 : gw1.gzBid = gwE.gzBid := F1.1.2.2.1
  obtain ⟨sz, hsz0, hsz8⟩ := hE.2.1
  have hsz1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz := by
    rw [hg1, hsz]; exact hsz0
  obtain ⟨a, _, _, hr, ha, hai, _, _, _, _, _⟩ := gzd_readsB h S1 hsz1 (by omega)
  rw [hg1] at hr hai
  refine ⟨a, hr, ha, fun ha0 => ?_, fun rv m' os' hpo => gzd_availPost_rv (gzd_ctx_availPost h userExt A Inf hpo),
    fun ha0 => ⟨?_, fun m' os' hpo => ?_, fun r m' os' hpo hrm1 => ?_⟩⟩
  · -- input available: no `gz_avail` call
    have B := gzd_oblB_of h userExt A Inf (strict := strict) (m := m) (os := os) (had := had) (n := n) hb S1 hsz1
      (by omega) (fun a' hai' ha' => by
        rw [hg1]
        exact gzd_oblC_state h userExt A Inf EX hE hS0 (by rw [hg1] at hai'; exact hai') (by omega) hb (fun hs => by
          obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp (hb hs)
          rw [hg1] at hai'
          rw [hai] at hai'; cases hai'
          exact ⟨rb, hrb, by rw [hN hs rb a hrb hai]; exact Nat.le_refl _⟩))
      (fun ag _ _ h0 => by rw [hg1, hai] at h0; cases h0; exact absurd rfl ha0)
      (fun _ h0 => by rw [hg1, hai] at h0; cases h0; exact absurd rfl ha0)
    rw [hg1] at B
    exact B
  · rw [show (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).gz = gw1.gzBid from hg1.symm]
    exact gzd_ctx_availPre h userExt A Inf hb (gzd_availPre_of S1 hsz1 (by omega) (by rw [hg1]; exact hhow))
  · have hpE := gzd_ctx_availPost h userExt A Inf hpo
    have hC := (gzr_availCoh_of_E hpE).2 gw1 (by rw [hg1]; rfl) S1
    obtain ⟨r, gw2, hrv, W, F⟩ := hC
    have hr1 : r = BitVec.ofInt 32 (-1) := by cases hrv; rfl
    have hrm : r.toInt = -1 := by rw [hr1]; decide
    have S2 := gzd_pre_of_post F.1
    have hg2 : gw2.gzBid = gwE.gzBid := F.1.2.2.1.trans hg1
    obtain ⟨_, hinv2, _, _, _, _⟩ := S2
    rcases hinv2 with ⟨_, hgzb, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, _, err, _, _,
      _, _, _, _, _, _, _, _, _, _, f11, _, _, _⟩
    obtain ⟨e1, e2, erv⟩ := readVal_i32_of_readIntField?_schema (gzStateLayoutOK_of_init h) rfl
      (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) rfl f11
    have hsat := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) erv
    rw [hg2] at hsat f11
    exact ⟨_, err, hsat, FieldVals.set_self _ _ _,
      EX.fail m os gwE had ob ooff n m1 os1 gw1 aout hE hS0 r gw2 m' os' W F hrm err f11⟩
  · have hpE := gzd_ctx_availPost h userExt A Inf hpo
    have hC := (gzr_availCoh_of_E hpE).2 gw1 (by rw [hg1]; rfl) S1
    obtain ⟨r', gw2, hrv, W, F⟩ := hC
    cases hrv
    have hW0 := W
    obtain ⟨hr01, _, _, _, _, wf1, _, _, _, wr0, _, wbud2, _⟩ := W
    have hr0 : r.toInt = 0 := by rcases hr01 with e | e; exact e; exact absurd e hrm1
    have S2 := gzd_pre_of_post F.1
    have hg2 : gw2.gzBid = gwE.gzBid := F.1.2.2.1.trans hg1
    have hsz2 : readNatField? prog.tags m' (.ptr gw2.gzBid 0) "gz_state" "size" = some sz := by
      have e := wf1 "size" (by decide)
      unfold readNatField? at hsz1 ⊢; rw [e]; exact hsz1
    have hb2 : strict = true → os'.readBudget.isSome = true := fun hs => wbud2 (hb hs)
    subst ha0
    have B := gzd_oblB_of h userExt A Inf (strict := strict) (m := m) (os := os) (had := had) (n := n) hb2 S2 hsz2
      (by omega) (fun a' hai' ha' => by
        rw [hg2]
        have hai'' : readNatField? prog.tags m' (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some a' := by
          rw [← hg2]; exact hai'
        have ha1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
          rw [hg1]; exact hai
        have hS2 := gzd_state_avail hE hS0 hW0 F hr0 hai hai'' (by omega)
        refine gzd_oblC_state h userExt A Inf EX hE hS2 hai'' (by omega) hb2 (fun hs => ?_)
        obtain ⟨rb1, hrb1⟩ := Option.isSome_iff_exists.mp (hb hs)
        obtain ⟨_, _, c3, _⟩ := wr0 hr0 0 a' ha1 hai'
        obtain ⟨rb', hrb', hlt⟩ := c3 (Nat.pos_of_ne_zero ha') rb1 hrb1
        have hlt32 := (gzd_readU32_strm h (Or.inl rfl) hai'').2
        refine ⟨rb', hrb', ?_⟩
        rw [hN hs rb1 0 hrb1 hai]
        exact Nat.le_of_lt (gzr_decompMeas_read hlt (by omega)))
      (fun ag hag hg0 h0 => by
        rw [hg2] at hag h0 ⊢
        exact (EX.eof m os gwE had ob ooff n m1 os1 gw1 aout hE hS0 r gw2 m' os' hW0 F hrm1 h0).1 ag hag hg0)
      (fun hag h0 hsz' sb hle base rv m'' os'' hpo' => by
        rw [hg2] at hag h0 hpo' ⊢
        exact (EX.eof m os gwE had ob ooff n m1 os1 gw1 aout hE hS0 r gw2 m' os' hW0 F hrm1 h0).2 hag hsz' sb hle base
          rv m'' os'' hpo')
    rw [hg2] at B
    exact B

end

end Zlib.Proof.GzreadDc
