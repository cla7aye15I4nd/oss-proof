import Zlib.Proof.Deflate.Main.PsmStep
import Zlib.Proof.Deflate.Main.PsmPre

/-!
# `deflate()` — INIT_STATE preset-dictionary pair (`Zlib.Proof.DeflateMainInitDict`)

`if (s->strstart != 0) { putShortMSB(s, (uInt)(strm->adler >> 16)); putShortMSB(s, (uInt)(strm->adler & 0xffff)); }`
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

theorem dm_u64_shr16 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec IntKind.u64.bits}
    {K : Val → CTy → Prop} (hk : ∀ r : BitVec IntKind.u64.bits, K (.int .u64 r) (.int .u64)) :
    vcBinary cfg tags m .shr (.int .u64 a) (.int .u64) (.int .i32 (BitVec.ofInt IntKind.i32.bits 16)) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  refine ⟨?_, hk _⟩
  simp [valIntNum, IntKind.signed, IntKind.bits, IntKind.promote, IntKind.rank]

theorem dm_u64_and_i {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec IntKind.u64.bits}
    {b : BitVec IntKind.i32.bits} {t1 : CTy} {K : Val → CTy → Prop} (ht : t1.intKind? = some .u64)
    (hk : ∀ r : BitVec IntKind.u64.bits, K (.int .u64 r) (.int .u64)) :
    vcBinary cfg tags m .bitAnd (.int .u64 a) t1 (.int .i32 b) (.int .i32) K := by
  unfold vcBinary
  rw [ht]
  exact ⟨trivial, hk _⟩

/-- `(uInt)` of a `uLong` value. -/
def dmCastU (bv : BitVec IntKind.u64.bits) : BitVec IntKind.u32.bits := BitVec.ofNat 32 bv.toNat

theorem dm_cast_u64_uInt (bv : BitVec IntKind.u64.bits) :
    vcPureCast? (.typedef "uInt" (.int .u32)) (.int .u64 bv) = some (.int .u32 (dmCastU bv)) := by
  simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum, dmCastU]

/-- The dictionary `if` statement of the INIT_STATE block. -/
def dmDictStmts : List AnnStmt := (dmInitStmts.drop 7).take 1

theorem dm_dict_if {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m6 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int} {ss ad : Nat}
    (hv lfv : BitVec IntKind.u32.bits)
    (hss : readNatField? prog.tags m6 (.ptr st 0) "internal_state" "strstart" = some ss)
    (had : readNatField? prog.tags m6 (.ptr sb soff) "z_stream_s" "adler" = some ad)
    (hpre1 : ∀ v, PutShortMSBPre prog gEnv m0 os0 m6 os [.ptr st 0, .int .u32 v])
    (hmid : ∀ v m6', FrozenPutShortMSBPost prog gEnv m0 os0 m6 os [.ptr st 0, .int .u32 v] .void m6' os →
      (∀ v', PutShortMSBPre prog gEnv m0 os0 m6' os [.ptr st 0, .int .u32 v']) ∧
      readNatField? prog.tags m6' (.ptr sb soff) "z_stream_s" "adler" = some ad)
    (hK0 : ss = 0 → K.normal
      { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os })
    (hK1 : ss ≠ 0 → ∀ a b m6' m7,
      FrozenPutShortMSBPost prog gEnv m0 os0 m6 os [.ptr st 0, .int .u32 a] .void m6' os →
      FrozenPutShortMSBPost prog gEnv m0 os0 m6' os [.ptr st 0, .int .u32 b] .void m7 os → K.normal
      { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m7, os := os }) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os }
      dmDictStmts := by
  have hok_d := internalStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  dsimp only [dmDictStmts]
  rw [show (dmInitStmts.drop 7).take 1 = [match dmInitStmts.drop 7 with | s :: _ => s | [] => .block []] by rfl]
  rw [vcStmtListGen_singleton_mk]
  dsimp only [dmInitStmts, dmInitThen, dmInitIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  vc_steps
  obtain ⟨hss32, _⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hss
  have rSS : readField? prog.tags m6 (.ptr st 0) "internal_state" "strstart" =
      some (.int .u32 (BitVec.ofNat 32 ss)) := dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl hss
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "strstart")
    (b := st) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rSS
  rw [vcExprR_lit_mk]
  refine dm_ne0 hss32 ?_
  simp only [vcBranch, vcTruthy]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  rotate_left
  · vc_steps
    exact hK0 (Classical.byContradiction fun hn => hc (by simp [hn, IntKind.bits]))
  vc_steps
  let ps := putShortMSBSpec h userExt
  have rAD : readField? prog.tags m6 (.ptr sb soff) "z_stream_s" "adler" =
      some (.int .u64 (BitVec.ofNat 64 ad)) := dm_rf_u64 hok_s rfl (by deflate_schema_field_tac) rfl had
  rw [h.base.gEnv_lookup_none "putShortMSB" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "putShortMSB" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_putShortMSB]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "putShortMSB" with
    | none => False | some spec => _
  rw [dm_ctr_psm h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨ps.sym_eq, ps.retTy_eq.symm, by rw [ps.paramTys_eq]; rfl, ps.variadic_eq.symm, ?_⟩
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "adler") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rAD
  rw [vcExprR_lit_mk]
  vc_steps
  refine dm_u64_shr16 (fun r => ?_)
  refine vcCast_of_pure (dm_cast_u64_uInt _) ?_
  have hco : ∀ mm : Mem, coerceCallArgs mm ps.spec.paramTys ps.spec.variadic
      [(.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (.int .u32 (dmCastU r), CTy.typedef "uInt" (CTy.int IntKind.u32))] =
      some [.ptr st 0, .int .u32 (dmCastU r)] := by
    intro mm
    rw [ps.paramTys_eq, ps.variadic_eq]
    simp [deflateTU_fn_putShortMSB, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid,
      Sem.ofIntCast, IntKind.signed, guard]
    try simp only [dmCastU]
    try (congr 1; exact BitVec.eq_of_toNat_eq (by simp))
  rw [hco]; dsimp only; rw [ps.pre_eq]
  refine ⟨hpre1 _, fun rv m6' os7 hpo => ?_⟩
  rw [ps.post_eq] at hpo
  have hpo1 := hpo
  obtain ⟨⟨hrv, hos7, _⟩, _⟩ := hpo
  subst hrv; subst hos7
  vc_steps
  have hm := hmid _ _ hpo1
  have rAD' : readField? prog.tags m6' (.ptr sb soff) "z_stream_s" "adler" =
      some (.int .u64 (BitVec.ofNat 64 ad)) := dm_rf_u64 hok_s rfl (by deflate_schema_field_tac) rfl hm.2
  rw [h.base.gEnv_lookup_none "putShortMSB" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "putShortMSB" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_putShortMSB]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "putShortMSB" with
    | none => False | some spec => _
  rw [dm_ctr_psm h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨ps.sym_eq, ps.retTy_eq.symm, by rw [ps.paramTys_eq]; rfl, ps.variadic_eq.symm, ?_⟩
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "adler") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rAD'
  rw [vcExprR_lit_mk]
  vc_steps
  refine dm_u64_and_i rfl (fun r => ?_)
  refine vcCast_of_pure (dm_cast_u64_uInt _) ?_
  clear hco
  have hco : ∀ mm : Mem, coerceCallArgs mm ps.spec.paramTys ps.spec.variadic
      [(.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (.int .u32 (dmCastU r), CTy.typedef "uInt" (CTy.int IntKind.u32))] =
      some [.ptr st 0, .int .u32 (dmCastU r)] := by
    intro mm
    rw [ps.paramTys_eq, ps.variadic_eq]
    simp [deflateTU_fn_putShortMSB, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid,
      Sem.ofIntCast, IntKind.signed, guard]
    try simp only [dmCastU]
    try (congr 1; exact BitVec.eq_of_toNat_eq (by simp))
  rw [hco]; dsimp only; rw [ps.pre_eq]
  refine ⟨hm.1 _, fun rv m7 os7 hpo => ?_⟩
  rw [ps.post_eq] at hpo
  have hpo2 := hpo
  obtain ⟨⟨hrv, hos7, _⟩, _⟩ := hpo
  subst hrv; subst hos7
  vc_steps
  have hss0 : ss ≠ 0 := fun h0 => hc (by simp [h0, IntKind.bits])
  first
    | exact hK1 hss0 _ _ _ _ hpo1 hpo2
    | (simp only [SymState.exitBlock, freeStack_nil, dmRegs3]; exact hK1 hss0 _ _ _ _ hpo1 hpo2)

/-- What the dictionary `if` leaves: nothing (no preset dictionary) or two `putShortMSB` calls. -/
def DMDictOut (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m6 m7 : Mem) (os : OSState)
    (st : BlockId) : Prop :=
  (readNatField? prog.tags m6 (.ptr st 0) "internal_state" "strstart" = some 0 ∧ m7 = m6) ∨
  (∃ ss, readNatField? prog.tags m6 (.ptr st 0) "internal_state" "strstart" = some ss ∧ ss ≠ 0 ∧
    ∃ a b m6', FrozenPutShortMSBPost prog gEnv m0 os0 m6 os [.ptr st 0, .int .u32 a] .void m6' os ∧
      FrozenPutShortMSBPost prog gEnv m0 os0 m6' os [.ptr st 0, .int .u32 b] .void m7 os)

/-- Named hypothesis: the INIT_STATE block after the preset-dictionary `if`
(`strm->adler = adler32(0, Z_NULL, 0); s->status = BUSY_STATE; flush_pending(strm); if (s->pending != 0) …`). -/
def DMInitRest3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf →
    (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    ∀ m5, DM6St prog m4 m5 st → DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw →
    readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" = some 42 →
    ∀ (hv lfv : BitVec IntKind.u32.bits),
    ∀ m6, FrozenPutShortMSBPost prog gEnv m0 os0 m5 os [.ptr st 0, .int .u32 hv] .void m6 os →
    ∀ m7, DMDictOut prog gEnv m0 os0 m6 m7 os st →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmBlkK (kJoinOf (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) (fun s' => ∃ m6, DMGzPre prog gEnv m0 os0 m3 m6 os sb soff flush dw lf ∧ DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw ∧ s' = { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os })))
      { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m7, os := os } (dmInitStmts.drop 8)

theorem dmInitRest2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hr3 : DMInitRest3 h userExt B) : DMInitRest2 h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
    m5 h6 hinv5 hs42 hv lfv m6 hpo
  have hpp := dmPsmPre_of h m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw
    hinv hinv3 m4 h4 hfc m5 h6 hinv5 hs42 hv
  have hr3' := hr3 m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    m4 h4 hfc m5 h6 hinv5 hs42 hv lfv m6 hpo
  have hok_s := zStreamLayoutOK_of_init h
  obtain ⟨hpre5, hpd5⟩ := hpp
  subst hdw
  obtain ⟨lb, pbs, _, _, _, _, _, _, _, _, _, _, _, r1, r2, _, _, _, _, _, _, _, _, _, _, _, _, k1, _, k3, _⟩ :=
    hinv5.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv5.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q5, _⟩ := hpos
  obtain ⟨ad, had5⟩ := hinv5.1.2.2.2.2.2.2.1
  have hstrm5 := dm_inv_strm hinv5
  have S1 := dmPsmPre_step hpre5 hpo
    (fun p q hp hq => by rw [hpd5] at hp; rw [r2] at hq; injection hp with hp; injection hq with hq; omega)
    (fun p hp => by rw [hpd5] at hp; injection hp with hp; exact Or.inr ⟨lb, r1, by omega⟩)
  have hN6 : ∀ fld, fld ≠ "pending" → readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [(S1 0).2.2 fld hf]
  have hpd6 := (S1 0).2.1 0 hpd5
  have had6 := dm_psm_adler hok_s hpre5 hpo hstrm5 had5
  have hstrm6 : readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
    ((S1 0).2.2 _ (by decide)).trans hstrm5
  rw [show dmInitStmts.drop 7 = dmDictStmts ++ dmInitStmts.drop 8 by rfl]
  refine vcStmtListGen_append (J := fun s' => ∃ m7, DMDictOut prog gEnv m0 os0 m6 m7 os dw.stBid ∧
      s' = { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush dw.stBid (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m7, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨m7, hd, rfl⟩; exact hr3' m7 hd
  have hss6 := (hN6 _ (by decide)).trans q5
  refine dm_dict_if h userExt B hv lfv hss6 had6 (fun v => (S1 v).1) (fun v m6' hpo' => ?_)
    (fun h0 => ⟨m6, Or.inl ⟨h0 ▸ hss6, rfl⟩, rfl⟩)
    (fun hne a b m6' m7 p1 p2 => ⟨m7, Or.inr ⟨_, hss6, hne, a, b, m6', p1, p2⟩, rfl⟩)
  have S2 := dmPsmPre_step ((S1 v).1) hpo'
    (fun p q hp hq => by
      rw [hpd6] at hp; rw [hN6 _ (by decide), r2] at hq; injection hp with hp; injection hq with hq; omega)
    (fun p hp => by
      rw [hpd6] at hp; injection hp with hp; exact Or.inr ⟨lb, by rw [hN6 _ (by decide)]; exact r1, by omega⟩)
  exact ⟨fun v2 => (S2 v2).1, dm_psm_adler hok_s ((S1 v).1) hpo' hstrm6 had6⟩

end Zlib.Proof
