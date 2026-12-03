import Zlib.Proof.Core.AutoHelpers
import Zlib.Code.«gzclose.c»

/-!
# Safety & Bounded-Termination Proof for `gzclose.c` (`Zlib.Proof.Gzclose`)

Proves `Zlib.Spec.ContractSafe` (memory safety, unconditional/bounded termination,
frame preservation, and leak freedom) for `gzclose` against `ZlibInv`, dispatching
to the frozen `gzclose_r` and `gzclose_w` specs from `FrozenGzreadSpecs` and
`FrozenGzwriteSpecs`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec

private theorem framePreserved_mono {m m' : Mem} {a1 a2 : BlockSet}
    (hsub : ∀ b, a1 b → a2 b) (h : FramePreserved m m' a1) :
    FramePreserved m m' a2 :=
  ⟨fun b hs hna => h.1 b hs (fun ha => hna (hsub b ha)),
   fun b blk hn hs hna => h.2 b blk hn hs (fun ha => hna (hsub b ha))⟩

private theorem framePreserved_blocks_eq {m m1 m2 : Mem} {allowed : BlockSet}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (h : FramePreserved m m1 allowed) :
    FramePreserved m m2 allowed :=
  ⟨fun b hs hna => (hblks b).trans (h.1 b hs hna),
   fun b blk hn hs hna => h.2 b blk hn ((hblks b).symm.trans hs) hna⟩

private theorem noHeapLeak_blocks_eq {m m1 m2 : Mem} {owned' : BlockSet}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (h : NoHeapLeak m m1 owned') :
    NoHeapLeak m m2 owned' :=
  fun b blk hs hk => h b blk ((hblks b).symm.trans hs) hk

private theorem readIntField?_gz_state_mode_val {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {gb : BlockId} {mode : Int}
    (hr : readIntField? prog.tags m (.ptr gb 0) "gz_state" "mode" = some mode) :
    ∃ bv : BitVec IntKind.i32.bits,
      Sem.readVal prog.tags m gb 24 (.int .i32) = some (.int .i32 bv) ∧ bv.toInt = mode := by
  have hfl : fieldLayout? prog.tags (.structTy "gz_state") "mode" = some (24, .int .i32) :=
    h.base.prog_tags_eq ▸ fieldLayout_gz_state_mode
  unfold readIntField? readField? at hr
  simp only [hfl, bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hr
  have h24 : Int64.ofInt ((24 : Nat) : Int) = (24 : Int64) := rfl
  rw [h24] at hr
  cases hrv : Sem.readVal prog.tags m gb 24 (.int .i32) with
  | none => simp [hrv] at hr
  | some v =>
    rw [hrv] at hr
    have hi32 : ∃ bv : BitVec IntKind.i32.bits, v = .int .i32 bv := by
      unfold Sem.readVal at hrv
      simp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, IntKind.bits,
        Nat.reduceDiv, bind, Option.bind] at hrv
      cases hmb : m.blocks gb with
      | none => simp [hmb] at hrv
      | some blk =>
        simp only [hmb] at hrv
        cases hal : Mem.isAligned blk 24 4 with
        | false => simp [hal, guard] at hrv
        | true =>
          simp only [hal, guard, ↓reduceIte] at hrv
          cases hrb : m.readBytes gb 24 4 with
          | none => simp [hrb] at hrv
          | some bs =>
            simp only [hrb] at hrv
            cases hdec : Mem.decodeInt .i32 bs with
            | none => simp [hdec] at hrv
            | some bv =>
              simp only [hdec, pure, Pure.pure, Option.some.injEq] at hrv
              exact ⟨bv, hrv.symm⟩
    rcases hi32 with ⟨bv, rfl⟩
    simp only [Option.some.injEq] at hr
    exact ⟨bv, rfl, hr⟩

private theorem gzclose_r_post_ret_i32 {tags : TypeEnv} {owned : BlockSet}
    {v v' : ClientView} {m m' : Mem} {file ret : Val}
    (hp : Zlib.Gzread.gzclose_r_contract.post tags owned v m [file] ret m' v') :
    (∃ r : BitVec IntKind.i32.bits, ret = .int .i32 r) ∧ v' = v.closeGz file m' := by
  simp only [Zlib.Gzread.gzclose_r_contract] at hp
  cases ret with
  | «int» k bv =>
    cases k with
    | i32 => exact ⟨⟨bv, rfl⟩, hp⟩
    | i8 | u8 | i16 | u16 | u32 | i64 | u64 => cases hp
  | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => cases hp

private theorem gzclose_w_post_ret_i32 {tags : TypeEnv} {owned : BlockSet}
    {v v' : ClientView} {m m' : Mem} {file ret : Val}
    (hp : Zlib.Gzwrite.gzclose_w_contract.post tags owned v m [file] ret m' v') :
    (∃ r : BitVec IntKind.i32.bits, ret = .int .i32 r) ∧ v' = v.closeGz file m' := by
  simp only [Zlib.Gzwrite.gzclose_w_contract] at hp
  cases ret with
  | «int» k bv =>
    cases k with
    | i32 => exact ⟨⟨bv, rfl⟩, hp⟩
    | i8 | u8 | i16 | u16 | u32 | i64 | u64 => cases hp
  | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => cases hp

private theorem gzclose_post_of_i32 {tags : TypeEnv} {owned : BlockSet}
    {v v' : ClientView} {m m' : Mem} {file : Val} {r : BitVec IntKind.i32.bits}
    (hv : v' = v.closeGz file m') :
    Zlib.Gzclose.gzclose_contract.post tags owned v m [file] (.int .i32 r) m' v' := by
  simpa [Zlib.Gzclose.gzclose_contract] using hv

private theorem gzclose_post_ret_i32 {tags : TypeEnv} {owned : BlockSet}
    {v v' : ClientView} {m m' : Mem} {file ret : Val}
    (hp : Zlib.Gzclose.gzclose_contract.post tags owned v m [file] ret m' v') :
    (∃ r : BitVec IntKind.i32.bits, ret = .int .i32 r) ∧ v' = v.closeGz file m' := by
  simp only [Zlib.Gzclose.gzclose_contract] at hp
  cases ret with
  | «int» k bv =>
    cases k with
    | i32 => exact ⟨⟨bv, rfl⟩, hp⟩
    | i8 | u8 | i16 | u16 | u32 | i64 | u64 => cases hp
  | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => cases hp

private def GzClosePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∀ v owned file, args = [file] → ZlibInv prog gEnv m0 os0 v owned m os → GzReady v file →
    ∃ owned' v',
      Zlib.Gzclose.gzclose_contract.post prog.tags owned v m [file] ret m' v' ∧
      ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
      OwnedFresh m owned owned' ∧
      OSStepPreserved m os os' ∧
      FramePreserved m m' (fun b =>
        owned b ∨ owned' b ∨ Zlib.Gzclose.gzclose_contract.modSet prog.tags owned v m [file] b ∨
        b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
      NoHeapLeak m m' owned' ∧
      (v'.isEmpty → ∀ b, ¬ owned' b) ∧
      os'.readBudget = os.readBudget

private theorem gzclose_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hr : FrozenGzreadSpecs prog gEnv m0 os0 userWrite userExt)
    (hw : FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt) :
    let specs : SpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
      SpecEnv.insert (SpecEnv.insert (emptySpecEnv _ _ _) hr.gzclose_r.spec) hw.gzclose_w.spec
    vcFn prog Zlib.Spec.zlibPointerConfig specs Zlib.Gzclose.gzcloseTU_fn_gzclose
      (annotateCStmt {} Zlib.Gzclose.gzcloseTU_fn_gzclose.body)
      (GzCloseRPre prog gEnv m0 os0) (GzClosePost prog gEnv m0 os0) := by
  intro specs m os args _ _ hpre
  rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
  dsimp only [Zlib.Gzclose.gzcloseTU_fn_gzclose, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rcases hrdy with rfl | ⟨⟨gb, rfl⟩, ⟨gb', hpb, hhas⟩⟩
  · -- Case 1: `file == NULL` -> returns `Z_STREAM_ERROR` (`-2`)
    vc_unfold
    refine ⟨by simp [sizeofTy_typedef, ptrDiffLimit_val],
      by simp [alignofTy_typedef], ?_⟩
    vc_unfold
    apply vcBranch_int_ne_zero (by decide)
    vc_unfold
    refine ⟨by decide, ?_⟩
    simp only [SymState.exitFn]
    intro v1 owned1 file1 hargs1 hInv1 hrdy1
    injection hargs1 with hfile1
    subst hfile1
    refine ⟨owned1, v1, gzclose_post_of_i32 (by simp [ClientView.closeGz, PtrBlock]), hInv1,
      fun _ h => Or.inl h, ⟨rfl, id, fun _ h => Or.inl h⟩,
      framePreserved_of_memUnchanged (MemUnchanged.refl m),
      noHeapLeak_of_blocks_eq (fun _ => rfl), hInv1.empty_owned, rfl⟩
  · -- Case 2: `file = .ptr gb 0` with `gb ∈ v.gzFiles`
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgw_bid, hgw_inv, _, _⟩ := hInv.lookup_gz hhas
    have hmode : ∃ mode : Int, readIntField? prog.tags m (.ptr gb 0) "gz_state" "mode" = some mode := by
      rcases hgw_inv with ⟨_, _, _, _, mode, _, _, _, _, _, _, _, _, _, _, _, _, hmd, _⟩
      exact ⟨mode, hgw_bid ▸ hmd⟩
    obtain ⟨mode, hmode_eq⟩ := hmode
    obtain ⟨modeBv, hread_mode, _⟩ := readIntField?_gz_state_mode_val h hmode_eq
    have hgb_blk : ∃ blk, m.blocks gb = some blk := by
      rcases hgw_inv.2.1 with ⟨blk, hblk, _⟩
      exact ⟨blk, hgw_bid ▸ hblk⟩
    have hal_gzf : alignofTy prog.tags (.structTy "gzFile_s") = 8 :=
      h.base.prog_tags_eq ▸ alignofTy_gzFile_s
    have hsz_gzf : sizeofTy prog.tags (.structTy "gzFile_s") = 24 :=
      h.base.prog_tags_eq ▸ sizeofTy_gzFile_s
    have hbase_r : (prog.fnStatics "gzclose" ++ prog.globalEnv).lookup "gzclose_r" = none := by
      rw [h.prog_fnStatics_gzclose, List.nil_append, h.base.globalEnv_eq]
      exact h.base.gEnv_lookup_none "gzclose_r" (by decide)
    have hbase_w : (prog.fnStatics "gzclose" ++ prog.globalEnv).lookup "gzclose_w" = none := by
      rw [h.prog_fnStatics_gzclose, List.nil_append, h.base.globalEnv_eq]
      exact h.base.gEnv_lookup_none "gzclose_w" (by decide)
    have hproto_r := h.prog_fnProtos_gzclose_r
    have hproto_w := h.prog_fnProtos_gzclose_w
    have hspec_r : specs "gzclose_r" = some hr.gzclose_r.spec := by
      have hsym_w : hw.gzclose_w.spec.sym = "gzclose_w" := hw.gzclose_w.sym_eq
      have hsym_r : hr.gzclose_r.spec.sym = "gzclose_r" := hr.gzclose_r.sym_eq
      dsimp only [specs]
      rw [SpecEnv.insert_ne _ _ (by rw [hsym_w]; decide)]
      rw [← hsym_r, SpecEnv.insert_self]
    have hspec_w : specs "gzclose_w" = some hw.gzclose_w.spec := by
      have hsym_w : hw.gzclose_w.spec.sym = "gzclose_w" := hw.gzclose_w.sym_eq
      dsimp only [specs]
      rw [← hsym_w, SpecEnv.insert_self]
    have hco_r : Sem.coerceCallArgs m hr.gzclose_r.spec.paramTys hr.gzclose_r.spec.variadic
        [(.ptr gb 0, .ptr (.structTy "gzFile_s"))] = some [.ptr gb 0] := by
      rw [hr.gzclose_r.paramTys_eq, hr.gzclose_r.variadic_eq]
      exact coerceCallArgs_singleton_scalar (by simp [ValScalarTyped, CTy.unqual])
    have hco_w : Sem.coerceCallArgs m hw.gzclose_w.spec.paramTys hw.gzclose_w.spec.variadic
        [(.ptr gb 0, .ptr (.structTy "gzFile_s"))] = some [.ptr gb 0] := by
      rw [hw.gzclose_w.paramTys_eq, hw.gzclose_w.variadic_eq]
      exact coerceCallArgs_singleton_scalar (by simp [ValScalarTyped, CTy.unqual])
    have hready : GzReady v (.ptr gb 0) := Or.inr ⟨⟨gb, rfl⟩, ⟨gb, rfl, hhas⟩⟩
    vc_unfold
    refine ⟨by simp [sizeofTy_typedef, ptrDiffLimit_val],
      by simp [alignofTy_typedef], ?_⟩
    vc_unfold
    apply vcBranch_int_eq_zero rfl
    vc_unfold
    vc_unfold
    vc_unfold
    vc_unfold
    refine ⟨?_, ?_⟩
    · simp [ValScalarTyped, CTy.unqual]
    · vc_bind
      vc_unfold
      vc_unfold
      refine ⟨rfl, hgb_blk, ?_⟩
      let firstBit := memberBit 0
        (if (CTy.structTy "gzFile_s").bitWidth?.isSome = true then
          max 1 (alignofTy prog.tags (CTy.structTy "gzFile_s"))
        else sizeofTy prog.tags (CTy.structTy "gzFile_s"))
        (max 1 (alignofTy prog.tags (CTy.structTy "gzFile_s")))
        (CTy.structTy "gzFile_s").bitWidth?
      let modeOff := memberBit
        (firstBit + (CTy.structTy "gzFile_s").bitWidth?.getD
          (8 * sizeofTy prog.tags (CTy.structTy "gzFile_s")))
        (if (CTy.int IntKind.i32).bitWidth?.isSome = true then
          max 1 (alignofTy prog.tags (CTy.int IntKind.i32))
        else sizeofTy prog.tags (CTy.int IntKind.i32))
        (max 1 (alignofTy prog.tags (CTy.int IntKind.i32)))
        (CTy.int IntKind.i32).bitWidth? / 8
      have h24 : Int64.ofInt (Int64.toInt 0 + (modeOff : Int)) = (24 : Int64) := by
        simp [modeOff, firstBit, memberBit, CTy.bitWidth?, hal_gzf, hsz_gzf,
          alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
      rw [h24, hread_mode]
      vc_unfold
      constructor
      · -- `state->mode == GZ_READ` -> call `gzclose_r(file)`
        intro _
        have hnot_enum : Sem.enumConst? prog.tags "gzclose_r" = none := by
          rw [h.base.prog_tags_eq]
          exact enumConst_none_of_not_mem (by decide)
        rw [hbase_r, hnot_enum, hproto_r, hspec_r]
        dsimp only [Option.map, CallSpec.toCallContract]
        refine ⟨hr.gzclose_r.sym_eq, hr.gzclose_r.retTy_eq.symm,
          by rw [hr.gzclose_r.paramTys_eq]; rfl, hr.gzclose_r.variadic_eq.symm, ?_⟩
        vc_unfold
        rw [hco_r]
        refine ⟨by rw [hr.gzclose_r.pre_eq]; exact ⟨v, owned, .ptr gb 0, rfl, hInv, hready⟩, ?_⟩
        intro rv m' os' hpo
        rw [hr.gzclose_r.post_eq] at hpo
        obtain ⟨owned0, v0, hcp0, _⟩ := hpo.1 v owned (.ptr gb 0) rfl hInv hready
        obtain ⟨⟨r, rfl⟩, _⟩ := gzclose_r_post_ret_i32 hcp0
        vc_unfold
        intro v1 owned1 file1 hargs1 hInv1 hrdy1
        obtain ⟨owned', v', hcp_r, hInv', hownf, hoss, hfr_r, hnhl, hempty, _, hbud⟩ :=
          hpo.1 v1 owned1 file1 hargs1 hInv1 hrdy1
        obtain ⟨_, hv'_eq⟩ := gzclose_r_post_ret_i32 hcp_r
        refine ⟨owned', v', gzclose_post_of_i32 hv'_eq, hInv', hownf, hoss, ?_, hnhl, hempty, hbud⟩
        refine framePreserved_mono (fun b hb => ?_) hfr_r
        rcases hb with h1 | h2 | h3 | h4 | h5 | h6
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · simp [Zlib.Gzread.gzclose_r_contract] at h3
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
      · -- `state->mode != GZ_READ` -> call `gzclose_w(file)`
        intro _
        have hnot_enum : Sem.enumConst? prog.tags "gzclose_w" = none := by
          rw [h.base.prog_tags_eq]
          exact enumConst_none_of_not_mem (by decide)
        rw [hbase_w, hnot_enum, hproto_w, hspec_w]
        dsimp only [Option.map, CallSpec.toCallContract]
        refine ⟨hw.gzclose_w.sym_eq, hw.gzclose_w.retTy_eq.symm,
          by rw [hw.gzclose_w.paramTys_eq]; rfl, hw.gzclose_w.variadic_eq.symm, ?_⟩
        vc_unfold
        rw [hco_w]
        refine ⟨by rw [hw.gzclose_w.pre_eq]; exact ⟨v, owned, .ptr gb 0, rfl, hInv, hready⟩, ?_⟩
        intro rv m' os' hpo
        rw [hw.gzclose_w.post_eq] at hpo
        obtain ⟨owned0, v0, hcp0, _⟩ := hpo.1 v owned (.ptr gb 0) rfl hInv hready
        obtain ⟨⟨r, rfl⟩, _⟩ := gzclose_w_post_ret_i32 hcp0
        vc_unfold
        intro v1 owned1 file1 hargs1 hInv1 hrdy1
        obtain ⟨owned', v', hcp_w, hInv', hownf, hoss, hfr_w, hnhl, hempty, _, hbud⟩ :=
          hpo.1 v1 owned1 file1 hargs1 hInv1 hrdy1
        obtain ⟨_, hv'_eq⟩ := gzclose_w_post_ret_i32 hcp_w
        refine ⟨owned', v', gzclose_post_of_i32 hv'_eq, hInv', hownf, hoss, ?_, hnhl, hempty, hbud⟩
        refine framePreserved_mono (fun b hb => ?_) hfr_w
        rcases hb with h1 | h2 | h3 | h4 | h5 | h6
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · simp [Zlib.Gzwrite.gzclose_w_contract] at h3
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

/-- Safety, bounded termination, frame preservation, and leak freedom for `gzclose`. -/
theorem gzclose_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hr : FrozenGzreadSpecs prog gEnv m0 os0 userWrite userExt)
    (hw : FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzclose.gzclose_contract := by
  have hwp : Zlib.Proof.CallWPTermSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Gzclose.gzcloseTU_fn_gzclose
      (GzCloseRPre prog gEnv m0 os0) (GzClosePost prog gEnv m0 os0) := by
    refine vcFn_to_callWPTermSpec h.prog_fns_gzclose
      (erase_annotateCStmt {} Zlib.Gzclose.gzcloseTU_fn_gzclose.body)
      (fun p hp => by
        simp only [Zlib.Gzclose.gzcloseTU_fn_gzclose, List.mem_singleton] at hp
        subst hp; rfl)
      (Or.inl (by decide))
      ?_
      (fun m os args hpre _ pv hpv => by
        rcases hpre with ⟨v, owned, file, rfl, _, hrdy⟩
        simp only [Zlib.Gzclose.gzcloseTU_fn_gzclose, List.zip, List.zipWith, List.mem_singleton] at hpv
        subst hpv
        rcases hrdy with rfl | ⟨⟨gb, rfl⟩, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨gb, 0, rfl⟩)
      (gzclose_vcFn h hr hw)
    intro m_in os_in args rv m1 m2 os' hle hblks hpo v owned file hargs hInv hrdy
    obtain ⟨owned', v', hcp, hInv', hownf, hoss, hfr, hnhl, hempty, hbud⟩ := hpo v owned file hargs hInv hrdy
    obtain ⟨⟨r, rfl⟩, hv'_eq⟩ := gzclose_post_ret_i32 hcp
    have hclose_eq : v.closeGz file m2 = v.closeGz file m1 := by
      unfold ClientView.closeGz
      cases PtrBlock file with
      | none => rfl
      | some b => simp [hblks b]
    refine ⟨owned', v', gzclose_post_of_i32 (hv'_eq.trans hclose_eq.symm),
      ZlibInv.roExt hInv' (roExt_of_blocks_eq_next hle hblks),
      hownf, hoss,
      framePreserved_blocks_eq hblks hfr, noHeapLeak_blocks_eq hblks hnhl, hempty, hbud⟩
  have hcs : Zlib.Proof.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Gzclose.gzcloseTU_fn_gzclose
      (GzCloseRPre prog gEnv m0 os0) (GzClosePost prog gEnv m0 os0) := by
    refine CallWPTermSpec.to_callSafeSpec hwp (by intro hf; simp [Zlib.Gzclose.gzcloseTU_fn_gzclose, CTy.isVoid, CTy.unqual] at hf) ?_ ?_
    · intro m os args ret m' os' hpre hpo
      rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
      obtain ⟨_, _, hcp, _⟩ := hpo v owned file rfl hInv hrdy
      obtain ⟨⟨r, rfl⟩, _⟩ := gzclose_post_ret_i32 hcp
      simpa [Zlib.Gzclose.gzcloseTU_fn_gzclose, CTy.isVoid, castVal_unqual, CTy.unqual] using
        C99.Proof.castVal_int_self m' .i32 r
    · intro m os args ret m' os' hpre hbud hpo
      rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, hos_b⟩ := hpo v owned file rfl hInv hrdy
      rw [hos_b]; exact hbud
  refine CallSafeSpec.to_contractSafe h.prog_fns_gzclose rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzclose
    (by simp [Zlib.Gzclose.gzcloseTU_fn_gzclose, Zlib.Gzclose.gzclose_contract])
    (fun p hp => by
      simp only [Zlib.Gzclose.gzcloseTU_fn_gzclose, List.mem_singleton] at hp
      subst hp; simp [IsSimpleParamTy, CTy.unqual])
    hcs
    (fun v owned m os args hInv hpre hawt _ _ => by
      obtain ⟨file, rfl, _⟩ := argsWellTyped_1 hawt
      exact ⟨v, owned, file, rfl, hInv, hpre⟩)
    (fun v owned m os args ret m' os' hInv hpre hawt _ hmodStream hpo => by
      obtain ⟨file, rfl, _⟩ := argsWellTyped_1 hawt
      obtain ⟨owned', v', hcp, hInv', hownf, hoss, hfr, hnhl, hempty, _⟩ := hpo v owned file rfl hInv hpre
      obtain ⟨⟨r, rfl⟩, _⟩ := gzclose_post_ret_i32 hcp
      have hnt : ∀ key k, (key, k) ∈ v.streams →
          ([file][0]? ≠ some (.ptr key.1 key.2) ∨
            (match Zlib.Gzclose.gzclose_contract.paramTys[0]?.map CTy.unqual with
             | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
          m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
          m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
        intro key k hmem _
        have hsome := hInv.stream_blk_some hmem
        have hnot_own : ¬ owned key.1 := by
          rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst, _⟩
          rw [← hms] at hmem; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
          have hkey : p.1 = key := congrArg Prod.fst hpe; subst hkey; exact (hst p hp).2.1
        have hnot_own' : ¬ owned' key.1 := fun ho' =>
          (hownf key.1 ho').elim hnot_own (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
        have hnot_mod : ¬ Zlib.Gzclose.gzclose_contract.modSet prog.tags owned v m [file] key.1 := fun hm => by
          have hbad := (hmodStream key k hmem hm).1
          dsimp only [Zlib.Gzclose.gzclose_contract, Option.map, CTy.unqual] at hbad
          injection hbad with hs
          exact absurd hs (by decide)
        have hne_err : key.1 ≠ os.errnoBlk := hInv.stream_ne_errno hmem
        have hne_str : os.strerrorBlk ≠ some key.1 := hInv.strerrorApart key k hmem
        have hne_str' : os'.strerrorBlk ≠ some key.1 := fun hs' =>
          (hoss.2.2 key.1 hs').elim hne_str (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
        have hbeq : m'.blocks key.1 = m.blocks key.1 := hfr.1 key.1 hsome (by
          rintro (h1 | h2 | h3 | h4 | h5 | h6)
          · exact hnot_own h1
          · exact hnot_own' h2
          · exact hnot_mod h3
          · exact hne_err h4
          · exact hne_str h5
          · exact hne_str' h6)
        simp [Mem.readBytes, hbeq]
      refine ⟨.int .i32 r, ?_, owned', v', hcp, hnt, hInv', hownf, hoss, ?_, hnhl, hempty⟩
      · simpa [Zlib.Gzclose.gzcloseTU_fn_gzclose, fnDefSig, CTy.isVoid, castVal_unqual, CTy.unqual] using
          C99.Proof.castVal_int_self m' .i32 r
      · refine framePreserved_mono (fun b hb => ?_) hfr
        rcases hb with h1 | h2 | h3 | h4 | h5 | h6
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))))

end Zlib.Proof
