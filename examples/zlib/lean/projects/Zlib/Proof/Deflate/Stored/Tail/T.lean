import Zlib.Proof.Deflate.Stored.Tail.S

/-!
# `deflate_stored` slides: statement shapes (`Zlib.Proof.DeflateStoredTailT`)

C1 slide: `block_start -= w_size; strstart -= w_size; zmemcpy(window, window + w_size, strstart);
if (matches < 2) matches++; have += w_size; if (insert > strstart) insert = strstart;`
A1 slide (inside `if (window_size - strstart <= used)`): the same without the `block_start` and `have` updates.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsSlBs : AnnStmt := .expr (.assign .subEq ((CExpr.var "s").arrow "block_start") ((CExpr.var "s").arrow "w_size"))
def dsSlSs : AnnStmt := .expr (.assign .subEq ((CExpr.var "s").arrow "strstart") ((CExpr.var "s").arrow "w_size"))
def dsSlCpy : AnnStmt := .expr ((CExpr.var "memcpy").call
  [(CExpr.var "s").arrow "window", CExpr.binary .add ((CExpr.var "s").arrow "window") ((CExpr.var "s").arrow "w_size"),
   (CExpr.var "s").arrow "strstart"])
def dsSlMt : AnnStmt := .ifStmt (.binary .lt ((CExpr.var "s").arrow "matches") (.lit 2))
  (.expr (.incDec .postInc ((CExpr.var "s").arrow "matches"))) none
def dsSlHv : AnnStmt := .expr (.assign .addEq (.var "have") ((CExpr.var "s").arrow "w_size"))
def dsSlIns : AnnStmt := .ifStmt (.binary .gt ((CExpr.var "s").arrow "insert") ((CExpr.var "s").arrow "strstart"))
  (.expr (.assign .eq ((CExpr.var "s").arrow "insert") ((CExpr.var "s").arrow "strstart"))) none

theorem dsC5Body_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsC5Body prog gEnv m0 os0 = .block [dsSlBs, dsSlSs, dsSlCpy, dsSlMt, dsSlHv, dsSlIns] := rfl

/-- `memcpy` precondition for two disjoint ranges of the same block (the window slide). -/
theorem ds_memcpy_pre_same {m : Mem} {os : OSState} {b : BlockId} {blk : Block} {od os_ : Int64} {len : Nat}
    {n : BitVec 64}
    (hb : m.blocks b = some blk) (hperm : blk.perm = .rw)
    (hinD : Mem.inBounds blk od len = true) (hinS : Mem.inBounds blk os_ len = true)
    (_hbytes : ∀ i < len, ∃ u, blk.bytes (os_.toInt.toNat + i) = .byte u)
    (hdis : od.toInt + len ≤ os_.toInt ∨ os_.toInt + len ≤ od.toInt) (hn : n.toNat = len) :
    MemcpyPre m os [.ptr b od, .ptr b os_, .int .u64 n] := by
  let bytes := (List.range n.toNat).map (fun i => blk.bytes (os_.toInt.toNat + i))
  have hinS' : Mem.inBounds blk os_ n.toNat = true := by rw [hn]; exact hinS
  have hrd : m.readBytes b os_ n.toNat = some bytes := readBytes_of_bounds hb hinS'
  have hdisj : Libc.ptrDisjointOrEq b od b os_ n.toNat = true := by
    unfold Libc.ptrDisjointOrEq; rw [hn]
    rcases hdis with h | h <;> simp [h]
  have hvw : Libc.validWritableRange m b od n.toNat = true := by
    rw [hn]; exact validWritableRange_iff.mpr ⟨blk, hb, hperm, hinD⟩
  exact ⟨b, b, od, os_, n, bytes, rfl, hdisj, hrd, hvw⟩

theorem ds_slide_coerce {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {m : Mem} {winBid : BlockId} {o1 o2 : Int64}
    {v : BitVec IntKind.u32.bits} {t1 t2 t3 : CTy} :
    Sem.coerceCallArgs m (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy
        (zlibExt_memcpy_iff_dw userExt)).paramTys
      (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).variadic
      [(.ptr winBid o1, t1), (.ptr winBid o2, t2), (.int .u32 v, t3)] =
      some [.ptr winBid o1, .ptr winBid o2, .int .u64 (BitVec.ofNat 64 v.toNat)] := by
  have hp_m : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).paramTys =
      [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
  have hv_m : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).variadic =
      false := rfl
  rw [hp_m, hv_m]
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
    Sem.ofIntCast, IntKind.signed]

/-- The slide copy `zmemcpy(s->window, s->window + s->w_size, s->strstart);` (shared by the C1 and A1
slides), with `strstart` already decreased by `w_size`. -/
theorem ds_slide_cpy_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {retTy : CTy}
    {r : RegEnv} {m : Mem} {os : OSState} {Kc : ContPost}
    {stBid winBid : BlockId} {wsz ss : Nat} {wblk : Block}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hregmc : r.lookup "memcpy" = none)
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hws : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some wsz)
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hwb : m.blocks winBid = some wblk) (hperm : wblk.perm = .rw)
    (hsz : wsz + ss ≤ wblk.size) (hle : ss ≤ wsz)
    (hbytes : ∀ j < ss, ∃ u, wblk.bytes (wsz + j) = .byte u)
    (hk : ∀ m2, MemcpyPost m os [.ptr winBid (Int64.ofNat 0), .ptr winBid (Int64.ofNat wsz),
        .int .u64 (BitVec.ofNat 64 ss)] (.ptr winBid (Int64.ofNat 0)) m2 os →
      Kc.normal (SymState.mk r [] m2 os)) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv retTy Kc
      (SymState.mk r [] m os) dsSlCpy := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hws32, hws_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hws
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  have hwsT : (BitVec.ofNat IntKind.u32.bits wsz).toNat = wsz := ds_toNat_ofNat32 wsz hws32
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hadd : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr winBid (Int64.ofNat 0))
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (wsz : Int) = some (.ptr winBid (Int64.ofNat wsz)) := by
    rw [ds_evalPtrAdd_u8 hwb rfl (Nat.zero_le _) (by omega) (by omega)]
    congr 3; omega
  have hto0 : (Int64.ofNat 0).toInt = 0 := rfl
  have htoW : (Int64.ofNat wsz).toInt = (wsz : Int) := int64_ofNat_toInt_dw (by omega)
  have hn64 : (BitVec.ofNat 64 ss).toNat = ss := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hpre : MemcpyPre m os [.ptr winBid (Int64.ofNat 0), .ptr winBid (Int64.ofNat wsz),
      .int .u64 (BitVec.ofNat 64 ss)] :=
    ds_memcpy_pre_same hwb hperm (inBounds_iff.mpr ⟨by rw [hto0]; omega, by rw [hto0]; simp; omega⟩)
      (inBounds_iff.mpr ⟨by rw [htoW]; omega, by rw [htoW, Int.toNat_natCast]; omega⟩)
      (fun i hi => by rw [htoW, Int.toNat_natCast]; exact hbytes i hi)
      (Or.inl (by rw [hto0, htoW]; omega)) hn64
  unfold dsSlCpy
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hregmc rfl memcpy_not_global memcpy_not_enum h.prog_fnProtos_memcpy ?_
  dsimp only [CTy.unqual]; rw [dsSpecs_memcpy]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hwin ?_
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hwin ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hws_rf ?_
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed, CTy.decay,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl, hwsT,
    show (Val.ptr winBid 0) = Val.ptr winBid (Int64.ofNat 0) from rfl, hadd, Option.map]
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [ds_slide_coerce h userExt, ds_toNat_ofNat32 ss hss32]
  dsimp only
  refine ⟨hpre, fun rv m2 os2 hpost => ?_⟩
  have hpost' := hpost
  obtain ⟨bd, bs, od, os_, n, hargs_mc, hrv, hos2, _⟩ := hpost'
  subst hos2
  have e := congrArg List.head? hargs_mc
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  subst hrv
  exact hk m2 hpost

/-! ## The C1 slide split at the copy -/

/-- State before the slide copy (after `block_start -= w_size; strstart -= w_size;`), with the entry state `sp`
of the slide body. -/
def DsSl2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (n : Nat) (s : SymState) : Prop :=
  ∃ sp : SymState, DsC1A prog gEnv m0 os0 s0 stBid flush sp ∧ DsC5At prog stBid true sp ∧ sp.regs.length = n ∧
    s.stack = [] ∧ s.os = sp.os ∧ s.regs = sp.regs ∧
    s.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧ s.regs.lookup "memcpy" = none ∧
    ∃ (winBid : BlockId) (wsz ss0 : Nat) (bs0 : Int) (wblk : Block),
      readNatField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "strstart" = some ss0 ∧
      readIntField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "block_start" = some bs0 ∧
      readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0) ∧
      readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz ∧
      readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some (ss0 - wsz) ∧
      readIntField? prog.tags s.mem (.ptr stBid 0) "internal_state" "block_start" = some (bs0 - wsz) ∧
      (∀ fld, fld ≠ "block_start" → fld ≠ "strstart" →
        readField? prog.tags s.mem (.ptr stBid 0) "internal_state" fld =
          readField? prog.tags sp.mem (.ptr stBid 0) "internal_state" fld) ∧
      MemMutRange sp.mem s.mem stBid 0 5968 ∧
      s.mem.blocks winBid = some wblk ∧ wblk.perm = .rw ∧ wsz + (ss0 - wsz) ≤ wblk.size ∧ ss0 - wsz ≤ wsz ∧
      (∀ j < ss0 - wsz, ∃ u, wblk.bytes (wsz + j) = .byte u) ∧
      (∃ mA, MemMutRange sp.mem mA stBid 152 160 ∧ MemMutRange mA s.mem stBid 172 176)

/-- State after the slide copy. -/
def DsSl3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (n : Nat) (s : SymState) : Prop :=
  ∃ (s2 : SymState) (winBid : BlockId) (wsz ss : Nat), DsSl2 prog gEnv m0 os0 s0 stBid flush n s2 ∧
    s.regs = s2.regs ∧ s.stack = [] ∧ s.os = s2.os ∧
    readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0) ∧
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz ∧
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    MemcpyPost s2.mem s2.os [.ptr winBid (Int64.ofNat 0), .ptr winBid (Int64.ofNat wsz),
      .int .u64 (BitVec.ofNat 64 ss)] (.ptr winBid (Int64.ofNat 0)) s.mem s.os

/-- Obligation (C1 slide, first part): `block_start -= w_size; strstart -= w_size;`. -/
def DsTailSlideAVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsC1A prog gEnv m0 os0 s0 stBid flush s → DsC5At prog stBid true s →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsSl2 prog gEnv m0 os0 s0 stBid flush s.regs.length } s [dsSlBs, dsSlSs]

/-- Obligation (C1 slide, last part): `if (matches < 2) matches++; have += w_size; if (insert > strstart)
insert = strstart;` and the block exit, ending in `DsC1B`. -/
def DsTailSlideBVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits) (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsSl3 prog gEnv m0 os0 s0 stBid flush n s →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := fun t => DsC1B prog gEnv m0 os0 s0 stBid flush (t.exitBlock n 0) } s
      [dsSlMt, dsSlHv, dsSlIns]

theorem dsTailSlideVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hA : DsTailSlideAVC h userExt) (hB : DsTailSlideBVC h userExt) : DsTailSlideVC h userExt := by
  intro K s0 s stBid flush mb used hr0 hs0 hent h1 hc _
  obtain ⟨r, stk, m, os⟩ := s
  have hstk : stk = [] := h1.1.1.1
  subst hstk
  rw [dsC5Body_shape, vcStmtGen_block_cons_mk]
  have e : [dsSlBs, dsSlSs, dsSlCpy, dsSlMt, dsSlHv, dsSlIns] =
      [dsSlBs, dsSlSs] ++ ([dsSlCpy] ++ [dsSlMt, dsSlHv, dsSlIns]) := rfl
  rw [e]
  refine vcStmtListGen_append (J := DsSl2 prog gEnv m0 os0 s0 stBid flush r.length) (fun _ => rfl) (fun _ => rfl)
    (hA (dsBlockK K r.length) s0 _ stBid flush mb used hr0 hs0 hent h1 hc) (fun s2 hs2 => ?_)
  refine vcStmtListGen_append (J := DsSl3 prog gEnv m0 os0 s0 stBid flush r.length) (fun _ => rfl) (fun _ => rfl)
    (ds_list_single ?_) (fun s3 hs3 => ?_)
  · obtain ⟨r2, stk2, m2, os2⟩ := s2
    have hs2' := hs2
    obtain ⟨sp, _, _, _, hstk2, _, _, hsr, hmc, winBid, wsz, ss0, bs0, wblk, _, _, hwin, hws, hss, _, _, _, hwb, hperm,
      hsz, hle, hbytes, _⟩ := hs2'
    simp only at hstk2 hsr hmc hwin hws hss hwb
    subst hstk2
    exact ds_slide_cpy_stmt h userExt hsr hmc hwin hws hss hwb hperm hsz hle hbytes
      (fun m3 hp => ⟨_, winBid, wsz, ss0 - wsz, hs2, rfl, rfl, rfl, hwin, hws, hss, hp⟩)
  · exact hB (dsBlockK K r.length) s0 s3 stBid flush mb used r.length hr0 hs0 hent hs3

end Zlib.Proof
