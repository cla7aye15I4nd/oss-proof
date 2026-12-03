import Zlib.Proof.Inflate.Auxiliary
import Zlib.Proof.Deflate.StateInit

/-!
# Shared Helpers for Small Public `deflate.c` APIs & `deflateUsed` (`Zlib.Proof.DeflateApiBase`)

Shared deflate-side lemmas (stream lookup, `StackSlotExt` transfer of `DeflateStateInv`,
`strm->state->fld` reads, scalar user-cell writes as `LocalEffect`) and the end-to-end
`ContractSafe` proof for `deflateUsed`.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

macro "dapi_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-! ## 1. Shared Deflate-Side Helpers -/

/-- Lookup of a live `deflate` stream witness in `ZlibInv`. -/
theorem ZlibInv.lookup_deflate {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os) {sb : BlockId} {soff : Int64}
    (hhas : ((sb, soff), .deflate) ∈ v.streams) :
    ∃ dw, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧ ¬ owned sb ∧
      (∀ b ∈ dw.ownedList, owned b) ∧ HeapBlocksFreshFromLib m0 os0 dw.ownedList := by
  obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
  cases sw with
  | inflate _ | inflateBack _ => cases hk
  | deflate dw => exact ⟨dw, hsw_inv.1, hnot_sb, hsw_own, hfr⟩

/-- `DeflateStateInv` transfers along `StackSlotExt` when the stream block exists. -/
theorem DeflateStateInv.slot {prog : Prog} {gEnv : Env} {m_clean m : Mem} {bs : List BlockId}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hslot : StackSlotExt bs m_clean m)
    (hsb : ∃ sblk, m_clean.blocks sb = some sblk)
    (hdw : DeflateStateInv prog.tags gEnv m_clean (.ptr sb soff) dw) :
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw := by
  obtain ⟨sblk, hsblk⟩ := hsb
  have heq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  exact DeflateStateInv'.congr_blocks
    (fun b hb => by
      obtain ⟨blk, hmb, _⟩ := DeflateStateInv.owned_heap hdw b hb
      exact hslot.agree b (hslot.not_mem_of_some hmb))
    ⟨readField?_congr_block prog.tags heq, readField?_congr_block prog.tags heq,
     readField?_congr_block prog.tags heq, readField?_congr_block prog.tags heq,
     readNatField?_congr_block prog.tags heq⟩ hdw

/-- `TypedCell` transfers along `StackSlotExt`. -/
theorem TypedCell.slot {tags : TypeEnv} {m_clean m : Mem} {bs : List BlockId} {p : Val} {ty : CTy}
    (hslot : StackSlotExt bs m_clean m) (htc : TypedCell tags m_clean p ty) :
    TypedCell tags m p ty := by
  rcases htc with ⟨b, off, blk, rfl, hb, hp, hin, hal⟩
  exact ⟨b, off, blk, rfl, hslot.blocks_eq_of_some hb, hp, hin, hal⟩

/-- `TypedCell` transfers along `MemBlocksUnchanged`. -/
theorem TypedCell.of_mu {tags : TypeEnv} {m m' : Mem} {p : Val} {ty : CTy}
    (hmu : MemBlocksUnchanged m m') (htc : TypedCell tags m p ty) :
    TypedCell tags m' p ty := by
  rcases htc with ⟨b, off, blk, rfl, hb, hp, hin, hal⟩
  exact ⟨b, off, blk, rfl, (hmu.2 b).trans hb, hp, hin, hal⟩

/-- Read an integer field through `strm->state->fld` (generalizes `vcExprR_strm_state_wrap`). -/
theorem vcExprR_strm_state_int {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {s : SymState}
    {sb stBid : BlockId} {soff : Int64} {vals_s : FieldVals}
    {fld : String} {n : Nat} {fty : CTy} {k : IntKind} {bv : BitVec k.bits}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_strm : StructAt prog.tags s.mem sb soff zStreamSchema true vals_s)
    (hr_strm : s.regs.lookup "strm" =
      some (.ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))))
    (hv_st : vals_s "state" = some (.ptr stBid 0))
    (hst_some : ∃ stblk, s.mem.blocks stBid = some stblk)
    (hfl : fieldLayout? prog.tags (.structTy "internal_state") fld = some (n, fty))
    (hu : fty.unqual = .int k) (hdec : fty.decay = .int k)
    (hrv : Sem.readVal prog.tags s.mem stBid (Int64.ofInt ((0 : Int64).toInt + (n : Nat))) fty =
      some (.int k bv))
    (hk : K (.int k bv) (.int k) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.arrow (.arrow (.var "strm") "state") fld) K := by
  unfold vcExprR
  refine vcExprR_arrow_var_structAt hr_strm (by decide) (by decide) rfl rfl hs_strm
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_st) ?_
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]; dsimp only
  unfold vcReadHeapPlace
  rw [hu]; dsimp only
  refine ⟨by simp [isNonAggRvalTy, hu], hst_some, (fun _ hp => by cases hp), ?_⟩
  rw [hrv, hdec]
  exact hk

/-- A single `writeBytes` as a pure-range `LocalEffect`. -/
theorem writeBytes_localEffect {m1 m2 : Mem} {os : OSState} {lb : BlockId} {loff : Int64}
    {bs : List MemByte} (hwb : m1.writeBytes lb loff bs = some m2) :
    LocalEffect m1 m2 os os [(lb, loff.toInt.toNat, loff.toInt.toNat + bs.length)]
      (fun _ => False) (fun _ => False) (fun _ => False) := by
  obtain ⟨hnext2, hoth2, _, lblk1, lblk2, hlb1, _, _, hlb2, hwa2⟩ := writeBytes_spec hwb
  refine ⟨by rw [hnext2]; exact Nat.le_refl _, rfl,
    fun x _ hnt _ _ => hoth2 x (fun heq => hnt ⟨_, .head _, heq.symm⟩),
    fun x blk hx htm _ => by
      rcases htm with ⟨r, hr, hrb⟩ | hf
      · simp at hr; subst hr; subst hrb; rw [hlb1] at hx; cases hx
        refine ⟨lblk2, hlb2, hwa2.1, fun _ i hni => ?_⟩
        rw [hwa2.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => False.elim (hni ⟨_, .head _, rfl, h1, h2⟩))]
      · exact False.elim hf,
    fun _ h => False.elim h,
    fun x blk hn hs => by
      by_cases hxl : x = lb
      · subst hxl; rw [hlb1] at hn; cases hn
      · rw [hoth2 x hxl, hn] at hs; cases hs⟩

/-- Writing an `int` value into a `TypedCell` of type `int`. -/
theorem writeVal_i32_cell {tags : TypeEnv} {m : Mem} {os : OSState} {lb : BlockId} {loff : Int64}
    {lblk : Block} (bv : BitVec IntKind.i32.bits)
    (hlb : m.blocks lb = some lblk) (hp : lblk.perm = .rw)
    (hin : Mem.inBounds lblk loff (sizeofTy tags (.int .i32)) = true)
    (hal : Mem.isAligned lblk loff (alignofTy tags (.int .i32)) = true) :
    ∃ m2, Sem.writeVal m lb loff (.int .i32) (.int .i32 bv) = some m2 ∧
      LocalEffect m m2 os os [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)]
        (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hal1 : Mem.isAligned lblk loff IntKind.i32.align = true := by
    simpa [Mem.isAligned, alignofTy_int] using hal
  have hin1 : Mem.inBounds lblk loff (Mem.encodeInt .i32 (BitVec.ofInt IntKind.i32.bits bv.toInt)).length = true := by
    rw [encodeInt_length]; simpa [Mem.inBounds, sizeofTy_int] using hin
  obtain ⟨m2, hwb⟩ := writeBytes_eq_some hlb hp hin1
  refine ⟨m2, ?_, ?_⟩
  · unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, CTy.unqual, CTy.intKind?, hlb, hal1,
      valAsInt?, IntKind.signed, ↓reduceIte, guard, bind, Option.bind]
    first | exact hwb | (simp only [pure, Pure.pure]; exact hwb) | simpa using hwb
  · have h := writeBytes_localEffect (os := os) hwb
    rw [encodeInt_length] at h; exact h

/-! ## 2. `deflateUsed` (`ContractSafe`) -/

def DeflateUsedPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr bitsPtr, args = [strmPtr, bitsPtr] ∧
    (strmPtr = .null ∨
     ∃ sb soff dw, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       DeflateStateInv prog.tags gEnv m strmPtr dw ∧
       (bitsPtr = .null ∨ TypedCell prog.tags m bitsPtr (.int .i32)))

def DeflateUsedPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr bitsPtr r, args = [strmPtr, bitsPtr] ∧ ret = .int .i32 r ∧
    (MemBlocksUnchanged m m' ∨
     ∃ sb soff lb loff, strmPtr = .ptr sb soff ∧ bitsPtr = .ptr lb loff ∧
       LocalEffect m m' os os [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)]
         (fun _ => False) (fun _ => False) (fun _ => False))

def deflateUsedAnn : AnnStmt :=
  annotateCStmt {} deflateTU_fn_deflateUsed.body

theorem deflateUsedAnn_erase :
    deflateUsedAnn.erase = deflateTU_fn_deflateUsed.body :=
  erase_annotateCStmt {} deflateTU_fn_deflateUsed.body

noncomputable def chkSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (deflateStateCheckSpec h userExt).spec

theorem chkSpecs_ctr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (chkSpecs h userExt).toContracts "deflateStateCheck" =
      some (deflateStateCheckSpec h userExt).spec.toCallContract := by
  have hs : (deflateStateCheckSpec h userExt).spec.sym = "deflateStateCheck" :=
    (deflateStateCheckSpec h userExt).sym_eq
  dsimp only [chkSpecs]
  rw [SpecEnv.toContracts_apply, ← hs, Zlib.Proof.SpecEnv.insert_self]; rfl

theorem deflateUsed_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (chkSpecs h userExt)
      deflateTU_fn_deflateUsed deflateUsedAnn
      (DeflateUsedPre prog gEnv m0 os0) (DeflateUsedPost prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, bitsPtr, rfl, hst_or⟩
  dsimp only [deflateTU_fn_deflateUsed, deflateUsedAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk,
    vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [chkSpecs_ctr h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  dapi_steps
  rcases hst_or with rfl | ⟨sb, soff, dw, rfl, htc, hdw, hbits_or⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨by decide, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [DeflateStateCheckReady, readField?] at hbad
    subst hrv1
    exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', .null, bitsPtr, _, rfl, rfl, Or.inl hmu⟩,
      fun hc => False.elim (hc (by decide))⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] =
          some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨(fun hbad => by cases hbad),
      ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, hdw.1.toStateCheckReady⟩⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · rcases hbad with hbad | hbad | hbad | hbad
        · cases hbad
        · rw [hdw.1.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.1] at hbad; cases hbad
      · exact hr
    subst hrv0
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hok_s := zStreamLayoutOK_of_init h
    have hok_d := internalStateLayoutOK_of_init h
    rcases hdw.1 with ⟨_, hhst, hst_f, _, _, _, _, _, _, _, _, _, _, hpbuf, _⟩
    rcases hpbuf with ⟨_, _, _, _, _, _, _, _, _, _, _, bu, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, r_bu, _⟩
    obtain ⟨_, _, hbu_rv⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_bu
    have hfl_bu : fieldLayout? prog.tags (.structTy "internal_state") "bi_used" = some (5944, .int .i32) :=
      hok_d.fieldLayoutSome ⟨"bi_used", 5944, .int .i32, 4, 4⟩
        (StructSchema.field?_mem (fld := "bi_used") (by deflate_schema_field_tac)).1
    have hrv_st := readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hst_f
    have hs_strm := ((typedCell_to_structAt_zStream h htc).withField (fld := "state")
      (by deflate_schema_field_tac) (by exact hrv_st)).of_blocks_eq (hmu.2 sb)
    obtain ⟨stblk, hstb, _⟩ := hhst
    have hst_some : ∃ stblk, m_chk.blocks dw.stBid = some stblk := ⟨stblk, (hmu.2 dw.stBid).trans hstb⟩
    -- `if (bits != Z_NULL) *bits = strm->state->bi_used; return Z_OK;`
    rcases hbits_or with rfl | ⟨lb, loff, lblk, rfl, hlb, hlp, hlin, hlal⟩
    · dapi_steps
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      dapi_steps
      exact ⟨rfl, hlib', .ptr sb soff, .null, 0, rfl, rfl, Or.inl hmu⟩
    · dapi_steps
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      vc_step; vc_step
      refine vcExprR_strm_state_int hs_strm rfl (FieldVals.set_self _ _ _) hst_some hfl_bu rfl rfl
        (by exact (readVal_eq_of_blocks_eq prog.tags (hmu.2 dw.stBid) _ _).trans hbu_rv) ?_
      dapi_steps
      have hlb1 : m_chk.blocks lb = some lblk := (hmu.2 lb).trans hlb
      obtain ⟨m2, hwr2, heff2⟩ := writeVal_i32_cell (os := os)
        (BitVec.ofInt IntKind.i32.bits bu) hlb1 hlp hlin hlal
      refine ⟨⟨lblk, hlb1⟩, (fun _ h => by cases h), ?_⟩
      dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual,
        CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed]
      simp only [↓reduceIte, BitVec.ofInt_toInt]
      refine ⟨⟨_, rfl⟩, ?_⟩
      rw [hwr2]
      dapi_steps
      have heff : LocalEffect m m2 os os [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)]
          (fun _ => False) (fun _ => False) (fun _ => False) :=
        LocalEffect.step_roExt_left (MemUnchanged.roExt hmu) heff2
      exact ⟨rfl, InflateAux.LibGlobalsOk.of_localEffect_rw hlib heff (fun rg hrg => by
          simp at hrg; subst hrg; exact ⟨lblk, hlb, hlp⟩),
        .ptr sb soff, .ptr lb loff, 0, rfl, rfl, Or.inr ⟨sb, soff, lb, loff, rfl, rfl, heff⟩⟩

noncomputable def deflateUsedSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflateUsed
      (DeflateUsedPre prog gEnv m0 os0) (DeflateUsedPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (chkSpecs h userExt)
    deflateTU_fn_deflateUsed deflateUsedAnn
    (DeflateUsedPre prog gEnv m0 os0) (DeflateUsedPost prog gEnv m0 os0)
    h.prog_fns_deflateUsed deflateUsedAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateUsed] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, bp0, rfl, hpre_or⟩ ⟨hos, _, sp1, bp1, r, hargs1, _, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2; subst ha1 ha2 hos
      rcases hpost_or with hmu | ⟨sb, so, lb, loff, rfl, rfl, heff⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨_, _, _, _, _, _, hbo⟩
        · cases hbad
        rcases hbo with hbad | ⟨_, _, lblk, hpt, hlb, _⟩
        · cases hbad
        cases hpt
        refine ⟨_, (fun _ => False), (fun _ => False), (fun _ => False), heff, fun x hx => ⟨?_, id⟩⟩
        rintro ⟨rg, hrg, hrx⟩; simp at hrg; subst hrg; dsimp only at hrx; subst hrx
        exact hslot.not_mem_of_some hlb hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, bp, r, hargs, hret, hdisj⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, bp, r, hargs, hret, hdisj.imp
        (fun hmu => ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩)
        (fun ⟨sb, so, lb, loff, h0, h1, heff⟩ => ⟨sb, so, lb, loff, h0, h1, heff.post_ext hle hblks⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, bp, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, bp, rfl, hor.imp id fun ⟨sb, so, dw, h1, htc, hdw, hbo⟩ => ?_⟩
      subst h1
      have hsb : ∃ sblk, m_clean.blocks sb = some sblk := by
        rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
      exact ⟨sb, so, dw, rfl, TypedCell.slot hslot htc, DeflateStateInv.slot hslot hsb hdw, hbo.imp id (TypedCell.slot hslot)⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, sp0, bp0, rfl, _⟩ ⟨rfl, hlib_a, sp1, bp1, r, hargs1, hret, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2; subst ha1 ha2
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, bp0, r, rfl, hret, ?_⟩
      rcases hpost_or with hmu | ⟨sb, so, lb, loff, rfl, rfl, heff⟩
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · exact Or.inr ⟨sb, so, lb, loff, rfl, rfl, heff.post_drop hslot (fun _ _ h => False.elim h)⟩)
    (deflateUsed_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Deflate.deflateUsed_contract`. -/
theorem deflateUsed_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateUsed_contract := by
  let fspec := deflateUsedSpec h userExt
  refine vcCallSafeSpec_to_ContractSafe h.prog_fns_deflateUsed rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_deflateUsed rfl
    (fun p hp => by simp [deflateTU_fn_deflateUsed] at hp; rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    fspec.spec.toSafeSpec fspec.sym_eq fspec.variadic_eq fspec.retTy_eq
    (by dsimp only [CallSpec.toSafeSpec]; rw [fspec.paramTys_eq])
    (fun v owned m os args hInv hcp hawt _ _ => by
      obtain ⟨strm, bits, rfl, _, _⟩ := argsWellTyped_2 hawt
      rcases hcp with ⟨hsa, hopt_b, _, _⟩
      dsimp only [CallSpec.toSafeSpec]; rw [fspec.pre_eq]
      refine ⟨hInv.toLibGlobalsOk, strm, bits, rfl, ?_⟩
      rcases hsa with rfl | ⟨⟨sb, so, rfl, hhas⟩, htc, _⟩
      · exact Or.inl rfl
      · obtain ⟨dw, hdw, _, _, _⟩ := ZlibInv.lookup_deflate hInv hhas
        exact Or.inr ⟨sb, so, dw, rfl, htc, hdw, hopt_b⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hdo hmodStream hpo => ?_)
  obtain ⟨strm, bits, rfl, _, _⟩ := argsWellTyped_2 hawt
  dsimp only [CallSpec.toSafeSpec] at hpo; rw [fspec.post_eq] at hpo
  rcases hpo with ⟨rfl, _, strm1, bits1, r, hargs1, rfl, hpost_or⟩
  injection hargs1 with ha1 hrest; injection hrest with ha2; subst ha1 ha2
  rcases hpost_or with hmu | ⟨sb, so, lb, loff, rfl, rfl, heff⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), rfl, hInv.roExt (MemUnchanged.roExt hmu)⟩
  · rcases hcp with ⟨hsa, hopt_b, hdisj_b, hpd_b⟩
    rcases hsa with hbad | ⟨⟨sb', so', hbase, _⟩, hcell, _⟩
    · cases hbad
    injection hbase with h1 h2; subst h1 h2
    rcases hopt_b with hbad | ⟨_, _, lblk, hpt, hlb, hlp, hbitsIn, _⟩
    · cases hbad
    cases hpt
    have hInv' := InflateAux.ZlibInv.mut_user_ranges (hmr_err := (errno_fp_single (mb := fun _ => False) (fun he => hdo (.ptr lb loff) (by simp) lb rfl (Or.inl he)) id).1) hInv heff
      (fun rg hrg => by simp at hrg; subst hrg; exact ⟨lblk, hlb, hlp⟩)
      (fun b ⟨rg, hrg, hrb⟩ => by simp at hrg; subst hrg; subst hrb; exact hdisj_b lb rfl)
      (fun key k hbk => by
        by_cases hit : TouchesBlock [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)] key.1
        · obtain ⟨rg, hrg, hrb⟩ := hit
          simp only [List.mem_singleton] at hrg
          subst rg
          have hkb : key.1 = lb := hrb.symm
          have hms := hmodStream key k hbk (by simp [Zlib.Deflate.deflateUsed_contract, writes, PtrBlock, hkb])
          have hkey_eq : key = (sb, so) := by
            rcases hms.2 with harg | ⟨_, _, _, hmulti, _⟩
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq] at harg
              exact Prod.ext harg.1.symm harg.2.symm
            · exact False.elim (by simp [Zlib.Deflate.deflateUsed_contract] at hmulti)
          subst hkey_eq
          have hsb_lb : sb = lb := hkb
          subst hsb_lb
          have layout := zStreamLayoutOK_of_init h
          have objectSize : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := layout.sizeEq
          have wordSize : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ _
          rw [wordSize, objectSize] at hpd_b
          simp only [SeparatedSlices, Zlib.Spec.DisjointByteRanges, ne_eq, not_true_eq_false, false_or,
            Nat.reduceEqDiff] at hpd_b
          have lo := (inBounds_iff.mp hbitsIn).1
          have pres : PreservesOutsideRange m m' sb loff 4 :=
            LocalEffect.to_preservesOutsideRange heff id id (by
              rintro i ⟨rg, hrg, _, hlow, hhigh⟩
              simp only [List.mem_singleton] at hrg
              subst rg
              dsimp at hlow hhigh
              omega)
          right
          intro fld member
          have found : ∃ fd, zStreamSchema.field? fld = some fd := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
          obtain ⟨fd, hfd⟩ := found
          exact pres.readField?_of_disjoint_cell layout rfl hfd hcell hpd_b
        · exact Or.inl hit)
      (fun _ h => False.elim h)
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)], (fun _ => False), (fun _ => False), (fun _ => False),
      owned, v, LocalEffect.to_osLocalEffect heff,
      (fun b _ htm => by
        rcases htm with ⟨rg, hrg, hrb⟩ | h | h
        · simp at hrg; subst hrg; subst hrb
          exact Or.inr (Or.inr (Or.inl ⟨.ptr lb loff, .head _, rfl⟩))
        · exact False.elim h
        · exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), rfl, hInv'⟩

end Zlib.Proof.DeflateApi
