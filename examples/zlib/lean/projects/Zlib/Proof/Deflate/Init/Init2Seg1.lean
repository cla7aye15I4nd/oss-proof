import Zlib.Proof.Deflate.Init.Init2Safe

/-!
# `deflateInit2_` segment 1 (`Zlib.Proof.DeflateInit2Seg1`): version / `stream_size` / `strm` checks
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem readVal_i8_of_strlenAt_d2 {tags : TypeEnv} {m : Mem} {vb : BlockId} {voff : Int64} {len : Nat}
    (hstr : m.strlenAt vb voff = some len) :
    ∃ bv : BitVec IntKind.i8.bits, Sem.readVal tags m vb voff (.int .i8) = some (.int .i8 bv) := by
  unfold Mem.strlenAt at hstr
  cases hblk : m.blocks vb with
  | none => simp [hblk] at hstr
  | some blk =>
    simp only [hblk, bind, Option.bind, guard] at hstr
    split at hstr
    · cases hstr
    · rename_i hgd
      have hge0 : 0 ≤ voff.toInt := Classical.byContradiction fun hneg => by
        rw [decide_eq_false hneg, Bool.false_and] at hgd; cases hgd
      dsimp only at hstr
      unfold Mem.strlenAt.go at hstr
      split at hstr
      · rename_i hlt_sz
        have hbyte0 : ∃ u : UInt8, blk.bytes voff.toInt.toNat = .byte u := by
          cases hby : blk.bytes voff.toInt.toNat with
          | byte u => exact ⟨u, rfl⟩
          | undef | ptrFrag _ _ _ | fnFrag _ _ => rw [hby] at hstr; cases hstr
        obtain ⟨u, hu⟩ := hbyte0
        have hin : Mem.inBounds blk voff IntKind.i8.bytes = true := by
          show Mem.inBounds blk voff 1 = true; rw [inBounds_iff]; omega
        have hal : Mem.isAligned blk voff IntKind.i8.align = true :=
          isAligned_iff.mpr ⟨hge0, by decide, Nat.mod_one _⟩
        have hrb : m.readBytes vb voff IntKind.i8.bytes = some [.byte u] := by
          unfold Mem.readBytes; dsimp only [bind, Option.bind]
          rw [hblk]; dsimp only; rw [hin]; simp only [guard_true]
          have hfn1 : (List.range IntKind.i8.bytes).map (fun i => blk.bytes (voff.toInt.toNat + i)) =
              [blk.bytes voff.toInt.toNat] := rfl
          rw [hfn1, hu]; rfl
        have hgd1 : (guard ([MemByte.byte u].length == IntKind.i8.bytes) : Option Unit) = some () := rfl
        unfold Sem.readVal; dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind]
        rw [hblk]; dsimp only [bind, Option.bind]; rw [hal]; simp only [guard_true]
        rw [hrb]; (try dsimp only [bind, Option.bind])
        unfold Mem.decodeInt; rw [hgd1]; dsimp only [bind, Option.bind, pure, Pure.pure, Mem.decodeInt.go]
        exact ⟨_, rfl⟩
      · cases hstr

theorem di2_fail_of_roExt
    {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {strmPtr verPtr : Val} {lv me wb ml st ss r : BitVec IntKind.i32.bits}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hro : ROExt m m') (hne0 : r.toInt ≠ 0)
    (hfx : ∀ sb soff, strmPtr = .ptr sb soff → ∀ fld,
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) :
    DeflateInit2Post2 prog gEnv m0 os0 m os [strmPtr, .int .i32 lv, .int .i32 me, .int .i32 wb,
      .int .i32 ml, .int .i32 st, verPtr, .int .i32 ss] (.int .i32 r) m' os := by
  have heff := LocalEffect.of_roExt (os := os) hro
  refine ⟨⟨⟨rfl, hlib.roExt hro, strmPtr, lv, me, wb, ml, st, ss, verPtr, r, rfl, rfl,
    LocalEffect.to_stackPostPreserved heff (fun _ h => by rcases h with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h),
    Or.inr ⟨hne0, (fun _ _ _ => PreservesOutsideRange.of_roExt hro),
      LocalEffect.to_framePreserved heff (fun _ _ _ => ⟨touchesBlock_nil _, id, id⟩) (fun _ _ _ => id),
      NoHeapLeak.of_roExt hro⟩⟩,
    strmPtr, [], (fun _ => False), (fun _ => False), rfl, heff,
    (fun _ h => by rcases h with h | h; exact False.elim (touchesBlock_nil _ h); exact False.elim h),
    fun _ h => False.elim h⟩,
    fun sp r' hhd hret => by
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      injection hret with _ hr; subst hr
      exact Or.inr ⟨hne0, fun _ => heff, fun sb soff hp =>
        ⟨Zlib.Proof.InflateSyncCopy.le_widen heff (fun _ h => by cases h),
         fun fld _ => by rw [hp]; exact hfx sb soff hp fld, Or.inl (by rw [hp]; exact hfx sb soff hp "state")⟩⟩⟩

/-- Annotated statement list of the `deflateInit2_` body. -/
def di2Stmts : List AnnStmt :=
  match deflateInit2Ann with
  | .block l => l
  | _ => []

theorem vcStmtGen_block_of_ne_d2 {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {l : List AnnStmt} (hne : l ≠ []) :
    vcStmtGen strict prog cfg contracts baseEnv retTy k
        { regs := r, stack := stk, mem := m, os := os } (.block l) =
      vcStmtListGen strict prog cfg contracts baseEnv retTy
        { normal := fun s' => k.normal (s'.exitBlock r.length stk.length)
          onBreak := fun s' => k.onBreak (s'.exitBlock r.length stk.length)
          onContinue := fun s' => k.onContinue (s'.exitBlock r.length stk.length)
          onReturn := k.onReturn
          onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock r.length stk.length) }
        { regs := r, stack := stk, mem := m, os := os } l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons hd tl => exact vcStmtGen_block_cons_mk

/-- Function-level continuation of `deflateInit2_` (as produced by `vcFn_nonVoid`). -/
def di2KF (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) : ContPost :=
  { normal := fun s' => DeflateInit2Post2 prog gEnv m0 os0 m os args .undef s'.exitFn s'.os
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := fun rv m' os' => DeflateInit2Post2 prog gEnv m0 os0 m os args rv m' os' }

/-- Block-level continuation (exit of the outer body block with 8 parameter registers). -/
def di2KB (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) : ContPost :=
  { normal := fun s' => (di2KF prog gEnv m0 os0 m os args).normal (s'.exitBlock 8 0)
    onBreak := fun s' => (di2KF prog gEnv m0 os0 m os args).onBreak (s'.exitBlock 8 0)
    onContinue := fun s' => (di2KF prog gEnv m0 os0 m os args).onContinue (s'.exitBlock 8 0)
    onReturn := (di2KF prog gEnv m0 os0 m os args).onReturn
    onGoto := fun lbl s' => (di2KF prog gEnv m0 os0 m os args).onGoto lbl (s'.exitBlock 8 0) }

/-- Registers after the version / `stream_size` / `strm` checks. -/
def di2Regs1 (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) : RegEnv :=
  [("wrap", Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), CTy.int IntKind.i32),
   ("s", Val.undef, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("stream_size", Val.int IntKind.i32 ss, CTy.int IntKind.i32),
   ("version", Val.ptr vb voff, (CTy.int IntKind.i8).const_.ptr),
   ("strategy", Val.int IntKind.i32 st, CTy.int IntKind.i32),
   ("memLevel", Val.int IntKind.i32 ml, CTy.int IntKind.i32),
   ("windowBits", Val.int IntKind.i32 wb, CTy.int IntKind.i32),
   ("method", Val.int IntKind.i32 me, CTy.int IntKind.i32),
   ("level", Val.int IntKind.i32 lv, CTy.int IntKind.i32),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

/-- Named hypothesis (segments 1b–5): the rest of the `deflateInit2_` body, from `strm->msg = Z_NULL;`
(`zalloc`/`zfree` defaulting, parameter validation, all allocations, failure path, `deflateReset`). -/
def DI2Tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (vlen : Nat),
    LibGlobalsOk prog gEnv m0 os0 m os →
    m.strlenAt vb voff = some vlen →
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") →
    (m0.blocks sb).isNone = true → sb ≠ os0.errnoBlk →
    (∃ za, readField? prog.tags m (.ptr sb soff) "z_stream_s" "zalloc" = some za ∧
      (za = .null ∨ (za = .fnPtr "zcalloc" ∧ ∃ op,
        readField? prog.tags m (.ptr sb soff) "z_stream_s" "opaque" = some op ∧
        (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)))) →
    (∃ zf, readField? prog.tags m (.ptr sb soff) "z_stream_s" "zfree" = some zf ∧
      (zf = .null ∨ zf = .fnPtr "zcfree")) →
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32)
      (di2KB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
        .int .i32 ml, .int .i32 st, .ptr vb voff, .int .i32 ss])
      { regs := di2Regs1 sb soff lv me wb ml st ss vb voff, stack := [], mem := m, os := os }
      (di2Stmts.drop 5)

/-- `DeflateInit2VC2` from segment 1 (proved here) and the named tail `DI2Tail`. -/
theorem deflateInit2VC2_of_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (htail : DI2Tail h userExt) :
    DeflateInit2VC2 h userExt := by
  unfold DeflateInit2VC2
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, lv, me, wb, ml, st, ss, ver, rfl, hver, hst⟩
  obtain ⟨b_mv, blk_mv, hstat, hmv0, hmvp, hmvk, hmvsz, _, _, _, hmvrv⟩ := h.deflateInit2_statics_prop
  rw [vcStmt_eq_vcStmtGen]
  rw [show deflateInit2Ann = .block (di2Stmts.take 5 ++ di2Stmts.drop 5) from by
    rw [List.take_append_drop]; rfl]
  dsimp only [fnEntryState, fnEntryPost, deflateTU_fn_deflateInit2_,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmtGen_block_of_ne_d2 (by rw [List.take_append_drop]; intro hc; cases hc)]
  refine vcStmtListGen_append (J := fun s' => ∃ sb soff vb voff, strmPtr = .ptr sb soff ∧ ver = .ptr vb voff ∧
      s' = { regs := di2Regs1 sb soff lv me wb ml st ss vb voff, stack := [], mem := m, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨sb, soff, vb, voff, rfl, rfl, rfl⟩
    rcases hver with hbad | ⟨vb', voff', vlen, hpt0, hvstr⟩
    · cases hbad
    injection hpt0 with e1 e2; subst e1 e2
    rcases hst with hbad | ⟨sb', soff', hpt, htc, hm0_sb, hsb_ne, hza, hzf⟩
    · cases hbad
    injection hpt with e1 e2; subst e1 e2
    exact htail m os sb soff lv me wb ml st ss vb voff vlen hlib hvstr htc hm0_sb hsb_ne hza hzf
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
  rw [vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  vc_steps
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  rcases hver with rfl | ⟨vb, voff, vlen, rfl, hvstr⟩
  · refine ⟨Val.noConfusion, ?_⟩
    vc_steps
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    exact ⟨⟨by decide, by decide⟩, di2_fail_of_roExt hlib (ROExt.refl m) (by decide) (fun _ _ _ _ => rfl)⟩
  · refine ⟨Val.noConfusion, ?_⟩
    vc_steps
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    obtain ⟨bv0, hru0⟩ := readVal_i8_of_strlenAt_d2 (tags := prog.tags) hvstr
    have hadd0_v : evalPtrAdd zlibPointerConfig prog.tags m (.ptr vb voff) (.const_ (.int .i8)) 0 =
        some (.ptr vb voff) := by
      simp [evalPtrAdd, zlibPointerConfig]
    rw [hadd0_v]; dsimp only [vcReadHeapPlace]
    have hvb_some : ∃ blk, m.blocks vb = some blk := by
      unfold Mem.strlenAt at hvstr
      cases hb : m.blocks vb with
      | none => simp [hb] at hvstr
      | some blk => exact ⟨blk, rfl⟩
    have hru0' : Sem.readVal prog.tags m vb voff (.const_ (.int .i8)) = some (.int .i8 bv0) := by
      simpa [Sem.readVal, CTy.unqual] using hru0
    rw [hru0']
    (try refine ⟨by decide, ?_⟩); (try refine ⟨hvb_some, ?_⟩); vc_steps
    rw [hstat]
    (try rw [vcExprR_index_mk]); vc_steps
    unfold vcReadHeapPlace; dsimp only [CTy.unqual, CTy.decay]
    vc_steps
    have hmb : m.blocks b_mv = some blk_mv :=
      BaseInv.global_block_eq_of_m0_size_ne h.base hlib.2.2 hmv0 (by omega)
    have hadd0_s : evalPtrAdd zlibPointerConfig prog.tags m (.ptr b_mv 0) (.const_ (.int .i8)) 0 =
        some (.ptr b_mv 0) := by
      simp [evalPtrAdd, zlibPointerConfig]
    have hrv_mv : Sem.readVal prog.tags m b_mv 0 (.const_ (.int .i8)) =
        some (.int .i8 (BitVec.ofNat 8 49)) := by
      have := (readVal_eq_of_blocks_eq prog.tags (hmb.trans hmv0.symm) _ _).trans hmvrv
      simpa [Sem.readVal, CTy.unqual] using this
    rw [hadd0_s]; dsimp only; rw [hrv_mv]
    refine ⟨⟨_, hmb⟩, ?_⟩
    vc_steps
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
    vc_steps
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      exact ⟨⟨by decide, by decide⟩, di2_fail_of_roExt hlib (ROExt.refl m) (by decide) (fun _ _ _ _ => rfl)⟩
    · vc_steps
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hok_s := zStreamLayoutOK_of_init h
      have hsz_zs : sizeofTy prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) = 112 := by
        rw [← sizeofTy_unqual]; exact hok_s.sizeEq
      (try rw [vcExprR_binary_mk]); vc_steps
      (try rw [vcExprR_sizeOfTy_mk])
      rw [hsz_zs]; vc_steps
      refine ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, di2_fail_of_roExt hlib (ROExt.refl m) (by decide) (fun _ _ _ _ => rfl)⟩,
        fun hc => False.elim (hc (by decide))⟩, fun _ => ?_⟩
      vc_steps
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      rcases hst with rfl | ⟨sb, soff, rfl, htc, hm0_sb, hsb_ne, hza, hzf⟩
      · refine ⟨Val.noConfusion, ?_⟩
        vc_steps
        refine ⟨fun _ => ⟨⟨by decide, by decide⟩, di2_fail_of_roExt hlib (ROExt.refl m) (by decide) (fun _ _ _ _ => rfl)⟩,
          fun hc => False.elim (hc (by decide))⟩
      · refine ⟨Val.noConfusion, ?_⟩
        vc_steps
        refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
        exact ⟨sb, soff, vb, voff, rfl, rfl, rfl⟩

end Zlib.Proof
