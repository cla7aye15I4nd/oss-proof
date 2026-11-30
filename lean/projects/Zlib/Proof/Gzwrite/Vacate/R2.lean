import Zlib.Proof.Gzwrite.Vacate.R

/-! # `gz_vacate` against `GzwVacatePostR`: VC wiring and the spec (`Zlib.Proof.GzwriteVacateR2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Callee environment of `gz_vacate` with the coherent `gz_comp`. -/
noncomputable def gzVacateSpecsC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_comp" => some C.spec
  | "memmove" => some (memmoveSpec h.prog_fns_memmove fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | _ => none

theorem gzw_vacPre_stepF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} (hX : GzWriteStepPre prog gEnv m0 os0 m os gw) : GzWriteStepPreCore false prog gEnv m0 os0 m os gw :=
  ⟨hX.1, GzStateInvBase.weaken id id (fun _ => rfl) hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2⟩

private theorem gzwvr2_inj {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63)
    (h : Int64.ofNat x = Int64.ofNat y) : x = y := by
  have := congrArg Int64.toInt h
  rw [int64_ofNat_toInt_of_lt hx, int64_ofNat_toInt_of_lt hy] at this; omega

/-- The extra clauses of `GzwVacatePostR` on the `gz_comp` path. -/
theorem gzw_vacR_mk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {sz : Nat} {ib : BlockId} {o availIn : Nat}
    {rv : Val} {m1 : Mem} {os1 : OSState} {a : Nat} {r : BitVec 32} {mX : Mem}
    (hp : GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hin : readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hni : readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)))
    (hav : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn)
    (hgt : sz < o + availIn) (hle : o + availIn ≤ 2 * sz)
    (hpo : GzCompPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 0] rv m1 os1)
    (hla : a ≤ availIn)
    (Fr : FrozenGzVacatePost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) mX os1)
    (T : GzwVacTransport prog gEnv m0 os0 m os gw.gzBid m1 os1 mX)
    (hv : readNatField? prog.tags mX (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a) :
    GzwVacatePostR prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) mX os1 := by
  have hpos : 0 < sz := by omega
  have hsz32 : sz < 2 ^ 32 := readNatField?_u32_lt (gzStateLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hsz
  refine ⟨Fr, fun gwX ha hX => ?_, fun gz ha hr => ?_, fun gz a0 a' ha _ ha0 ha' => ?_⟩
  · have hg : gwX.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
    obtain ⟨gwY, hgY, _, _, FY⟩ := hpo.2 gwX 0 (by rw [hg]; rfl) (gzw_vacPre_stepF hX) sz (by rw [hg]; exact hsz) hpos
    exact ⟨gwY, hgY, T gwX gwY (hgY.trans hg) FY⟩
  · exfalso
    have hg : gz = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
    subst hg
    obtain ⟨gwp, _, hargsp, hstepP, _, _⟩ := hp
    have hgp : gwp.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsp; exact hargsp.symm
    have hmd := hstepP.2.2.1
    rw [hgp] at hmd
    rcases hr sz hsz hpos hmd ib hin _ availIn hni hav with ⟨h0, hc⟩ | ⟨o', ho', hle'⟩
    · rcases hc with hc | ⟨o', ho', hc⟩
      · cases hc
      · injection hc with _ hc'
        have := gzwvr2_inj (by omega) (by omega) hc'
        omega
    · injection ho' with _ ho''
      have := gzwvr2_inj (by omega) (by omega) ho''
      omega
  · have hg : gz = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
    subst hg
    rw [hav] at ha0; cases ha0
    rw [hv] at ha'; cases ha'
    exact hla

theorem gzVacate_main_of_postR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0))
    (P : GzVacatePostHypR prog gEnv m0 os0)
    (m : Mem) (os : OSState) (gw : GzWitness) (hp : GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (sz : Nat) (ib : BlockId) (o availIn : Nat)
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hin : readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hni : readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)))
    (hav : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn)
    (hgt : sz < o + availIn) (hle : o + availIn ≤ 2 * sz) :
    GzVacateMainVC prog (gzVacateSpecsC h userExt C).toContracts gEnv
      (fnEntryPost gzwriteTU_fn_gz_vacate (GzwVacatePostR prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid := by
  have hctr : (gzVacateSpecsC h userExt C).toContracts "gz_comp" = some C.spec.toCallContract := rfl
  have hsym : C.spec.sym = "gz_comp" := C.sym_eq
  unfold GzVacateMainVC
  dsimp only [gzVacateBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gz_vacate]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_cast_mk, vcExprR_cast_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_comp ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨hsym, C.retTy_eq.symm, by rw [C.paramTys_eq], C.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzVacateRegs]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco : Sem.coerceCallArgs m C.spec.paramTys C.spec.variadic
      [(.ptr gw.gzBid 0, CTy.ptr gzStateAnonTy), (Sem.ofIntCast .i32 0, .int .i32)] = some [.ptr gw.gzBid 0, .int .i32 0] := by
    rw [C.paramTys_eq, C.variadic_eq]
    dsimp only [gzwriteTU_fn_gz_comp, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
      Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
    simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl
  rw [hco]
  dsimp only
  rw [C.pre_eq]
  refine ⟨gzVacate_compPre hp, ?_⟩
  intro rv m1 os1 hpo
  rw [C.post_eq] at hpo
  unfold vcCast
  simp only [vcPureCast?, CTy.unqual, CTy.isVoid, ↓reduceIte]
  obtain ⟨a, q, blk, hmid, hla, F0, F1⟩ := P m os gw hp sz ib o availIn hsz hin hni hav hgt hle rv m1 os1 hpo.1
  refine gzVacate_tail h hmid (fun ha0 m2 hm hn => ?_) (fun ha0 => ?_)
  · obtain ⟨Fr, T, hv⟩ := F0 ha0 m2 hm hn
    exact gzw_vacR_mk h hp hsz hin hni hav hgt hle hpo hla Fr T hv
  exact gzVacate_move h (memmoveSpec h.prog_fns_memmove fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
    rfl rfl rfl rfl rfl rfl rfl hmid ha0 (fun m2 m3 blk1 x1 x2 x3 x4 x5 x6 r hr => by
      obtain ⟨Fr, T, hv⟩ := F1 ha0 m2 m3 blk1 x1 x2 x3 x4 x5 x6 r hr
      exact gzw_vacR_mk h hp hsz hin hni hav hgt hle hpo hla Fr T hv)


theorem gzVacateBodyVCR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0))
    (m : Mem) (os : OSState) (gw : GzWitness) (hp : GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0]) :
    GzVacateRestVC prog (gzVacateSpecsC h userExt C).toContracts gEnv
      (fnEntryPost gzwriteTU_fn_gz_vacate (GzwVacatePostR prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid :=
  gzVacate_if1 h hp
    (fun sz nextIn availIn hs hn ha hc => ⟨gzVacate_ret0 hp sz nextIn availIn hs hn ha hc,
      fun gwX _ hX => ⟨gwX, rfl, gzw_frozenStep_refl hX⟩, fun _ _ _ => rfl,
      fun _ _ _ _ h1 _ _ => absurd h1
        (fun h => Val.noConfusion h (fun _ hb => (by decide : (0 : BitVec 32) ≠ 1) (eq_of_heq hb)))⟩)
    (gzVacate_main_of_postR h userExt C (gzVacatePostHypR_holds h) m os gw hp)

theorem gzw_vacatePostR_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzwVacatePostR prog gEnv m0 os0 m os args rv m1 os') :
    GzwVacatePostR prog gEnv m0 os0 m os args rv m2 os' :=
  ⟨frozenGzVacatePost_ext hle hblks hpo.1,
    fun gwX ha hX => let ⟨gw', hg, F⟩ := hpo.2.1 gwX ha hX; ⟨gw', hg, F.post_ext hle hblks⟩, hpo.2.2.1,
    fun gz a a' ha h1 h2 h3 => hpo.2.2.2 gz a a' ha h1 h2 (by rw [readNatField?_congr_block prog.tags (hblks gz)] at h3; exact h3)⟩

theorem gzw_vacatePostR_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzVacatePre prog gEnv m0 os0 m_clean os args)
    (hpo : GzwVacatePostR prog gEnv m0 os0 m os args rv m_after os') :
    GzwVacatePostR prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hp0 := hp
  obtain ⟨gw0, _, hargs0, hstep0, _⟩ := hp0
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hn0 : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  have hgzOf : ∀ gz, args = [.ptr gz 0] → gz ∉ bs := fun gz ha => by
    have : gz = gw0.gzBid := by
      rw [ha] at hargs0; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs0; exact hargs0
    rw [this]; exact hn0
  refine ⟨frozenGzVacatePost_drop hslot hstk hp hpo.1, fun gwX ha hX => ?_, fun gz ha hr => ?_,
    fun gz a a' ha h1 h2 h3 => ?_⟩
  · obtain ⟨gw', hg, F⟩ := hpo.2.1 gwX ha (hslot.gzWriteStepPreCore hX)
    exact ⟨gw', hg, F.drop hslot hstk hX.1⟩
  · exact hpo.2.2.1 gz ha (GzWriteRest.congr_block (hslot.agree _ (hgzOf gz ha)) hr)
  · have hn := hgzOf gz ha
    refine hpo.2.2.2 gz a a' ha h1 (by rw [readNatField?_congr_block prog.tags (hslot.agree _ hn)]; exact h2) ?_
    rw [readNatField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hn)] at h3; exact h3

private theorem gzwvr_params_scalar : ∀ q ∈ gzwriteTU_fn_gz_vacate.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzwriteTU_fn_gz_vacate, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl

/-- **`gz_vacate` against `GzwVacatePostR`**, from the coherent `gz_comp` spec. -/
noncomputable def gzVacateSpecR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (GzwVacatePostR prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (gzVacateSpecsC h userExt C) gzwriteTU_fn_gz_vacate
    (annotateCStmt {} gzwriteTU_fn_gz_vacate.body) _ _
    h.prog_fns_gz_vacate (erase_annotateCStmt _ _) gzwvr_params_scalar (Or.inl rfl)
    gzw_vacatePostR_ext gzVacatePre_mono (fun hslot hp hpo => frozenGzVacatePost_stack hslot hp hpo.1)
    (fun hslot hp hpo => gzw_vacatePostR_drop hslot (frozenGzVacatePost_stack hslot hp hpo.1).2.1 hp hpo)
    (by
      rw [vcFn_nonVoid rfl rfl rfl]
      intro m os args _ _ hpre
      have hpre0 := hpre
      obtain ⟨gw, _, rfl, _⟩ := hpre
      rw [vcStmt_eq_vcStmtGen, show prog.fnStatics gzwriteTU_fn_gz_vacate.name = [] from h.prog_fnStatics_gz_vacate,
        List.nil_append, h.base.globalEnv_eq]
      exact gzVacate_decl h (gzVacateBodyVCR h userExt C m os gw hpre0))

end Zlib.Proof
