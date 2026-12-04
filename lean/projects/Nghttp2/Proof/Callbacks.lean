import Nghttp2.Proof.LoopFreeTerm

/-!
# Verified Proofs for `lib/nghttp2_callbacks.c` (`Nghttp2.Proof.Callbacks`)

Proves all **31** public APIs of `nghttp2_callbacks.c` (100% of the TU):
- `nghttp2_session_callbacks_new` (via reusable `alloc_out_call_ok`)
- `nghttp2_session_callbacks_del` (via reusable `free_del_call_ok`)
- All 29 `nghttp2_session_callbacks_set_*` function-pointer setters (via one generic
  `SepLogic.PCM` lemma `cb_setter_call_ok`).
-/

set_option maxRecDepth 20000

namespace Nghttp2.Proof.Callbacks

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Nghttp2.Spec Nghttp2.Lib.Callbacks Nghttp2.Proof Nghttp2.Proof.PCM Nghttp2.Proof.LoopFreeTerm

/-! ## 1. Reusable Generic `*_new` (`calloc` out-param) & `*_del` (`free`) Proofs -/

theorem framePreserved_of_allocOutPost {tags : TypeEnv} {m m' : Mem} {p : Val} {tag : String} {ret : Int32}
    (hpost : AllocOutPost tags m m' p tag ret) :
    FramePreserved m m' (allocWrites m p) := by
  refine ⟨?_, fun _ _ hnone _ hna => False.elim (hna (Or.inr hnone))⟩
  intro k hsome hna
  have hneP : PtrBlock p ≠ some k := by
    intro hpb; exact hna (Or.inl ⟨p, List.Mem.head _, hpb⟩)
  rcases hpost with ⟨_, _, hkeep⟩ | ⟨_, b, _, _, hnoneB, _, _, _, _, _, _, hkeep⟩
  · exact hkeep k hneP
  · have hneB : k ≠ b := by
      intro heq; subst heq; simp [hnoneB] at hsome
    exact hkeep k hneB hneP

theorem framePreserved_of_freePost {m m' : Mem} {p : Val}
    (hpre : FreePre (fun _ => False) m p)
    (hpost : FreePost m m' p) :
    FramePreserved m m' (writes [p]) := by
  rcases hpre with rfl | ⟨b, blk, rfl, _, hb, _⟩
  · have heq := hpost.1 rfl
    exact ⟨fun k _ _ => heq k, fun k _ hnone hsome _ => by rw [heq k, hnone] at hsome; cases hsome⟩
  · obtain ⟨hnoneB, hkeep⟩ := hpost.2 b rfl
    refine ⟨?_, ?_⟩
    · intro k _ hna
      have hne : k ≠ b := fun heq => hna ⟨.ptr b 0, List.Mem.head _, by subst heq; rfl⟩
      exact hkeep k hne
    · intro k _ hnone hsome hna
      have hne : k ≠ b := fun heq => hna ⟨.ptr b 0, List.Mem.head _, by subst heq; rfl⟩
      rw [hkeep k hne, hnone] at hsome; cases hsome

theorem globalsKept_of_freePost {errno : BlockId} {m0 m m' : Mem} {p : Val}
    (kept : GlobalsKept errno m0 m)
    (hpre : FreePre (LibGlobals errno m0) m p)
    (hpost : FreePost m m' p) :
    GlobalsKept errno m0 m' := by
  intro k blk hb0 hne hgk
  have hpres := kept k blk hb0 hne hgk
  rcases hpre with rfl | ⟨b, _, rfl, hnotOwn, _, _⟩
  · exact (hpost.1 rfl k).trans hpres
  · have hkb : k ≠ b := fun heq => by subst heq; exact hnotOwn ⟨blk, hb0, hne, hgk⟩
    exact ((hpost.2 b rfl).2 k hkb).trans hpres

private theorem calloc_mul_eq {k n sz : Nat}
    (hpos : 0 < sz) (hlim : sz < ptrDiffLimit)
    (hsz : k * n < ptrDiffLimit)
    (hk : BitVec.ofNat 64 k = BitVec.ofNat 64 1)
    (hn : BitVec.ofNat 64 n = BitVec.ofNat 64 sz) :
    k * n = sz := by
  have hpdl := ptrDiffLimit_val
  have hkMod : k % 2 ^ 64 = 1 := by
    have h1 := congrArg BitVec.toNat hk
    simpa [BitVec.toNat_ofNat] using h1
  have hnMod : n % 2 ^ 64 = sz := by
    have h1 := congrArg BitVec.toNat hn
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sz < 2 ^ 64 by omega)] at h1
    exact h1
  have hkPos : 0 < k := Classical.byContradiction fun hc => by
    have hk0 : k = 0 := by omega
    subst hk0; simp at hkMod
  have hnPos : 0 < n := Classical.byContradiction fun hc => by
    have hn0 : n = 0 := by omega
    subst hn0; simp at hnMod; omega
  have hkLt : k < 2 ^ 64 := Classical.byContradiction fun hc => by
    have hge : 2 ^ 64 ≤ k := by omega
    have hmul : 2 ^ 64 ≤ k * n := Nat.le_trans hge (Nat.le_mul_of_pos_right k hnPos)
    omega
  have hnLt : n < 2 ^ 64 := Classical.byContradiction fun hc => by
    have hge : 2 ^ 64 ≤ n := by omega
    have hmul : 2 ^ 64 ≤ k * n := Nat.le_trans hge (Nat.le_mul_of_pos_left n hkPos)
    omega
  rw [Nat.mod_eq_of_lt hkLt] at hkMod
  rw [Nat.mod_eq_of_lt hnLt] at hnMod
  rw [hkMod, hnMod, Nat.one_mul]

private theorem freeStack_singleton_blocks (m : Mem) (bp : BlockId) (k : BlockId)
    (hstk : ∀ blk, m.blocks bp = some blk → blk.kind = .stack) :
    (m.freeStack [bp]).blocks k = if k = bp then none else m.blocks k := by
  unfold Mem.freeStack
  by_cases hkb : k = bp
  · subst hkb
    simp only [List.contains, List.elem, beq_self_eq_true, ↓reduceIte]
    cases hb : m.blocks k with
    | none => rfl
    | some blk => simp [hstk blk hb]
  · simp only [List.contains, List.elem, beq_false_of_ne hkb, Bool.false_eq_true, hkb, ↓reduceIte]

private theorem alloc_blocks_eq (m : Mem) (sz align : Nat) (perm : Perm) (kind : AllocKind)
    (base : UInt64) (init : Nat → MemByte) (hsz : sz < ptrDiffLimit) (hal : 0 < align)
    (hba : base.toNat % align = 0) (k : BlockId) :
    (m.alloc sz align perm kind base init hsz hal hba).2.blocks k =
      if k = m.nextBlock then
        some { size := sz, align := align, perm := perm, kind := kind, baseAddr := base,
               bytes := init, sizeLt := hsz, alignPos := hal, baseAligned := hba }
      else m.blocks k := by
  unfold Mem.alloc
  by_cases hk : k = m.nextBlock
  · subst hk; simp
  · simp [hk]

private theorem writeBytes_blocks_self {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    {blk : Block} (hb : m.blocks b = some blk) (hw : m.writeBytes b off bs = some m') :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧
      blk'.perm = blk.perm ∧ blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr := by
  unfold Mem.writeBytes at hw
  split at hw
  · next hnone => rw [hb] at hnone; cases hnone
  · next blk0 hb0 =>
    rw [hb, Option.some.injEq] at hb0; subst hb0
    split at hw
    · injection hw with hm; subst hm
      exact ⟨{ size := blk.size, align := blk.align, perm := blk.perm, kind := blk.kind,
               baseAddr := blk.baseAddr,
               bytes := fun i => if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bs.length
                 then bs[i - off.toInt.toNat]?.getD .undef else blk.bytes i,
               sizeLt := blk.sizeLt, alignPos := blk.alignPos, baseAligned := blk.baseAligned },
        by simp, rfl, rfl, rfl, rfl, rfl⟩
    · cases hw

private theorem readVal_ptr_eq_void {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {el : CTy} :
    Sem.readVal tags m b off (.ptr el) = Sem.readVal tags m b off (.ptr .void) := by
  cases hb : m.blocks b with
  | none => simp [Sem.readVal, CTy.unqual, hb]
  | some blk =>
    cases hal : Mem.isAligned blk off 8 with
    | false => simp [Sem.readVal, CTy.unqual, hb, hal, guard, failure, Alternative.failure]
    | true =>
      cases hr : m.readBytes b off 8 with
      | none => simp [Sem.readVal, CTy.unqual, hb, hr]
      | some bs =>
        cases hd : Mem.decodePtr bs with
        | none => simp [Sem.readVal, CTy.unqual, hb, hr, hd]
        | some v => cases v <;> simp [Sem.readVal, CTy.unqual, hb, hal, hr, hd]

private theorem writeVal_ptr_writeBytes {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {el : CTy} {v : Val}
    (hv : v = .null ∨ ∃ bp po, v = .ptr bp po)
    (hw : Sem.writeVal m b off (.ptr el) v = some m') :
    (v = .null ∧ m.writeBytes b off Mem.encodeNull = some m' ∧
      Sem.readVal tags m' b off (.ptr el) = some .null) ∨
    (∃ bp po, v = .ptr bp po ∧ m.writeBytes b off (Mem.encodePtr bp po) = some m' ∧
      Sem.readVal tags m' b off (.ptr el) = some (.ptr bp po)) := by
  unfold Sem.writeVal at hw
  simp only [CTy.unqual, bind] at hw
  cases hb : m.blocks b with
  | none => rw [hb] at hw; cases hw
  | some blk =>
    rw [hb] at hw; simp only [Option.bind_some] at hw
    by_cases hal : Mem.isAligned blk off 8 = true
    · simp only [hal, guard_true, Option.bind_some] at hw
      rcases hv with rfl | ⟨bp, po, rfl⟩
      · have hwb : m.writeBytes b off Mem.encodeNull = some m' := hw
        left; refine ⟨rfl, hwb, ?_⟩
        obtain ⟨blk', hb', _, _, _, _, hba'⟩ := writeBytes_blocks_self hb hwb
        have hal'2 : Mem.isAligned blk' off 8 = true := by
          unfold Mem.isAligned at hal ⊢; rw [hba']; exact hal
        have hrb : m'.readBytes b off 8 = some Mem.encodeNull := by
          simpa using readBytes_writeBytes_same hb hwb
        unfold Sem.readVal; simp only [CTy.unqual, bind, hb', Option.bind_some, hal'2, guard_true, hrb, decodePtr_encodeNull, pure, Pure.pure]
      · have hwb : m.writeBytes b off (Mem.encodePtr bp po) = some m' := hw
        right; refine ⟨bp, po, rfl, hwb, ?_⟩
        obtain ⟨blk', hb', _, _, _, _, hba'⟩ := writeBytes_blocks_self hb hwb
        have hal'2 : Mem.isAligned blk' off 8 = true := by
          unfold Mem.isAligned at hal ⊢; rw [hba']; exact hal
        have hrb : m'.readBytes b off 8 = some (Mem.encodePtr bp po) := by
          simpa using readBytes_writeBytes_same hb hwb
        unfold Sem.readVal; simp only [CTy.unqual, bind, hb', Option.bind_some, hal'2, guard_true, hrb, decodePtr_encodePtr, pure, Pure.pure]
    · simp [hal, guard, failure, Alternative.failure] at hw

private theorem writeBytes_some_of_cell {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    {bs : List MemByte}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hin : Mem.inBounds blk off bs.length = true) :
    ∃ m', m.writeBytes b off bs = some m' := by
  unfold Mem.writeBytes
  split
  · next hnone => rw [hb] at hnone; cases hnone
  · next blk0 hb0 =>
    rw [hb, Option.some.injEq] at hb0; subst hb0
    simp only [hrw, beq_self_eq_true, Bool.true_and, hin, ↓reduceIte]
    exact ⟨_, rfl⟩

private theorem writeVal_ptr_some_of_cell {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    {el : CTy} {v : Val}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hin : Mem.inBounds blk off 8 = true) (hal : Mem.isAligned blk off 8 = true)
    (hv : v = .null ∨ ∃ bp po, v = .ptr bp po) :
    ∃ m', Sem.writeVal m b off (.ptr el) v = some m' := by
  unfold Sem.writeVal
  simp only [CTy.unqual, bind, hb, Option.bind_some, hal, guard_true]
  rcases hv with rfl | ⟨bp, po, rfl⟩
  · exact writeBytes_some_of_cell hb hrw (by simpa using hin)
  · exact writeBytes_some_of_cell hb hrw (by simpa using hin)

private theorem enumConst_calloc : enumConst? linked.tags "calloc" = none := by
  rw [enumConst_eq_aux]; rfl
private theorem enumConst_free : enumConst? linked.tags "free" = none := by
  rw [enumConst_eq_aux]; rfl
private theorem enumConst_nomem : enumConst? linked.tags "NGHTTP2_ERR_NOMEM" = some (-901) := by
  rw [enumConst_eq_aux]; rfl

theorem writePlace_rval {tags : TypeEnv} {m m2 : Mem} {b : BlockId} {off : Int64}
    {ty rty : CTy} {v cv : Val}
    (hcast : (match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .bool | .flt _ => castVal m ty v
      | .bitField base w _ => (integerForStore? base v).bind fun (_, iv) => bitFieldVal base w (bitFieldBits base w iv)
      | _ => some v) = some cv)
    (hwr : Sem.writeVal m b off ty cv = some m2) :
    writePlace tags m b off ty (.rval v rty) = some (.rval cv ty, m2) := by
  unfold writePlace; cases h : ty.unqual <;> simp_all [Bind.bind, Option.bind]

theorem stepExprPure_assignEq {prog : Prog} {cfg : PointerConfig} {m m2 : Mem} {env : Env}
    {b : BlockId} {off : Int64} {ty : CTy} {rv res : ExprRes} {fs : List ExprFrame}
    (hwp : writePlace prog.tags m b off ty rv = some (res, m2)) :
    stepExprPure prog cfg env m [] (.ret rv (.assignRhsF .eq b off ty :: fs)) =
      some (.ret res fs, m2, [⟨b, off, sizeofTy prog.tags ty⟩]) := by
  unfold stepExprPure; simp [ModSet.conflicts, assignOpToBin?, hwp]

/-- Reusable `Goal.safety` proof for both `nghttp2_session_callbacks_new` and `nghttp2_option_new`! -/
theorem alloc_out_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {fnName tag pName : String} {fn : FnDef} {sz : Nat}
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {outP : Val}
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (.int .i32, [.ptr (.ptr (.typedef tag (.structTy tag)))], false))
    (hfnDef : fn = {
      name := fnName
      retTy := .int .i32
      params := [{ name := pName, ty := .ptr (.ptr (.typedef tag (.structTy tag))) }]
      variadic := false
      body := .block [
        .expr (.assign .eq (.deref (.var pName))
          (.call (.var "calloc") [.lit 1 .i32 .none .dec none, .paren (.sizeOfTy (.typedef tag (.structTy tag)))])),
        .ifStmt (.binary .eq (.deref (.var pName)) (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none))))
          (.block [.returnStmt (some (.var "NGHTTP2_ERR_NOMEM"))])
          none,
        .returnStmt (some (.lit 0 .i32 .none .dec none))
      ]
    })
    (hsz : sizeofTy prog.tags (.structTy tag) = sz)
    (hszSty : sizeofTy prog.tags (.typedef tag (.structTy tag)) = sz)
    (hpos : 0 < sz) (hlim : sz < ptrDiffLimit)
    (hpNe1 : pName ≠ "calloc") (hpNe2 : pName ≠ "NGHTTP2_ERR_NOMEM")
    (hpre : OutPtrCell prog.tags (LibGlobals os0.errnoBlk m0) m outP) :
    ∃ s, callState prog env m os fnName [outP] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.int .i32) rv ∧
        (match rv with
         | .int .i32 r => AllocOutPost prog.tags m m' outP tag (Int32.ofBitVec r)
         | _ => False) ∧
        FramePreserved m m' (allocWrites m outP) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  subst hfnDef
  obtain ⟨⟨ob, ooff, oblk, rfl, hob, horw, hoin, hoal⟩, hdisj⟩ := hpre
  have hcall : ∃ s, callState linked versionEnv m os fnName [.ptr ob ooff] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  let sty := CTy.typedef tag (.structTy tag)
  let pty := CTy.ptr sty
  let ppty := CTy.ptr pty
  have hsz8 : sizeofTy linked.tags (.ptr .void) = 8 := sizeofTy_scalar linked.tags (rfl : scalarKind? (.ptr .void) = some .ptr)
  have hal8 : alignofTy linked.tags (.ptr .void) = 8 := alignofTy_scalar linked.tags (rfl : scalarKind? (.ptr .void) = some .ptr)
  rw [hsz8] at hoin; rw [hal8] at hoal
  let sizeTy := CTy.typedef "size_t" (.int .u64)
  have hfnCalloc : linked.fns "calloc" = none := linked_fns_calloc
  have hprotoCalloc : linked.fnProtos "calloc" = some (.ptr .void, [sizeTy, sizeTy], false) := rfl
  have hnomemLookup : versionEnv.lookup "NGHTTP2_ERR_NOMEM" = none := rfl
  have hcallocLookup : versionEnv.lookup "calloc" = none := rfl
  have hstatFn : linked.fnStatics fnName = [] := rfl
  have hszP : max 1 (sizeofTy baseProg.tags (.ptr (.ptr (.typedef tag (.structTy tag))))) = 8 := by
    rw [sizeofTy_scalar baseProg.tags (rfl : scalarKind? (.ptr (.ptr (.typedef tag (.structTy tag)))) = some .ptr)]; rfl
  have halP : max 1 (alignofTy baseProg.tags (.ptr (.ptr (.typedef tag (.structTy tag))))) = 8 := by
    rw [alignofTy_scalar baseProg.tags (rfl : scalarKind? (.ptr (.ptr (.typedef tag (.structTy tag)))) = some .ptr)]; rfl
  have hd : stepDet linked strict s = some (.callFn fnName (.fnPtr (.int .i32) [ppty] false)
      [(.ptr ob ooff, .void)] [] .returnVal versionEnv [] m os (.stop (.int .i32))) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
  have hwp : ∀ n, WP linked strict ng2Ext n s (fun rv m' _ =>
      ∃ r : BitVec 32, rv = .int .i32 r ∧
        AllocOutPost linked.tags m m' (.ptr ob ooff) tag (Int32.ofBitVec r)) := by
    intro n
    have hco : coerceCallArgs m [ppty] false [(.ptr ob ooff, .void)] = some [.ptr ob ooff] := rfl
    refine wp_of_call_internal hd hfn hco ?_ ?_
    · have h1 : (8 : Nat) < ptrDiffLimit := by decide
      have h2 : (0 : Nat) < 8 := by decide
      have h3 : (0 : UInt64).toNat % 8 = 0 := by decide
      let blk0 : Block := { size := 8, align := 8, perm := .rw, kind := .stack, baseAddr := 0,
                            bytes := fun _ => .undef, sizeLt := h1, alignPos := h2, baseAligned := h3 }
      have hwrP : ∃ m1, Sem.writeVal
          (m.alloc 8 8 .rw .stack 0 (fun _ => .undef) h1 h2 h3).2
          m.nextBlock 0 ppty.stripConst (.ptr ob ooff) = some m1 :=
        writeVal_ptr_some_of_cell (blk := blk0) (el := pty) (by rw [alloc_blocks_eq]; simp [blk0]) rfl
          rfl rfl (Or.inr ⟨ob, ooff, rfl⟩)
      obtain ⟨m1, hm1⟩ := hwrP
      refine ⟨(pName, m.nextBlock, ppty) :: versionEnv, [m.nextBlock], m1, ?_⟩
      unfold pushCallParams
      simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.nil_append]
      rw [hszP, halP]
      simp only [h1, h2, h3, ↓reduceDIte]
      have hfst : (m.alloc 8 8 .rw .stack 0 (fun _ => .undef) h1 h2 h3).1 = m.nextBlock := rfl
      rw [hfst]
      exact (by rw [hm1] : (Sem.writeVal _ m.nextBlock 0 ppty.stripConst (.ptr ob ooff)).bind _ = _)
    · intro base callEnv callBlks m1 hpush
      unfold pushCallParams at hpush
      simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.nil_append] at hpush
      rw [hszP, halP] at hpush
      split at hpush
      · next hlt8 =>
        split at hpush
        · next hpos8 =>
          split at hpush
          · next hba0 =>
            let mAlloc := (m.alloc 8 8 .rw .stack (base 0) (fun _ => .undef) hlt8 hpos8 hba0).2
            let bParam := m.nextBlock
            have hfst' : (m.alloc 8 8 .rw .stack (base 0) (fun _ => .undef) hlt8 hpos8 hba0).1 = bParam := rfl
            rw [hfst'] at hpush
            have hbParam_ne_ob : ob ≠ bParam := by
              intro heq; subst heq
              exact absurd hob (by rw [m.fresh m.nextBlock (Nat.le_refl _)]; simp)
            have hnbAlloc : mAlloc.nextBlock = m.nextBlock + 1 := rfl
            cases hwrParam : Sem.writeVal mAlloc bParam 0 ppty.stripConst (.ptr ob ooff) with
            | none =>
              have hwrParam' : Sem.writeVal mAlloc bParam 0 (CTy.ptr (CTy.ptr (.typedef tag (.structTy tag)))).stripConst (.ptr ob ooff) = none := hwrParam
              rw [hwrParam'] at hpush; cases hpush
            | some m1' =>
              have hwrParam' : Sem.writeVal mAlloc bParam 0 (CTy.ptr (CTy.ptr (.typedef tag (.structTy tag)))).stripConst (.ptr ob ooff) = some m1' := hwrParam
              rw [hwrParam'] at hpush
              simp only [Option.bind_some, pushCallParams, Option.some.injEq, Prod.mk.injEq] at hpush
              obtain ⟨rfl, rfl, hm1eq⟩ := hpush
              subst m1
              have hwrParamBytes : mAlloc.writeBytes bParam 0 (Mem.encodePtr ob ooff) = some m1' ∧
                  Sem.readVal linked.tags m1' bParam 0 ppty = some (.ptr ob ooff) := by
                rcases writeVal_ptr_writeBytes (tags := linked.tags) (el := pty) (Or.inr ⟨ob, ooff, rfl⟩) hwrParam with
                  ⟨hc, _, _⟩ | ⟨bp, po, heq, hwb, hrd⟩
                · cases hc
                · injection heq with h1 h2; subst h1 h2; exact ⟨hwb, hrd⟩
              have hm1_blocks : ∀ k, k ≠ bParam → m1'.blocks k = m.blocks k := by
                intro k hk
                rw [writeBytes_blocks_ne hwrParamBytes.1 hk]; change (m.alloc _ _ _ _ _ _ _ _ _).2.blocks k = _
                rw [alloc_blocks_eq]; simp [bParam] at hk; simp [hk]
              have hm1_bParam_stk : ∀ blk, m1'.blocks bParam = some blk → blk.kind = .stack := by
                intro blk hblk
                have hmAllocB : mAlloc.blocks bParam = some
                    ({ size := 8, align := 8, perm := .rw, kind := .stack,
                       baseAddr := base 0, bytes := fun _ => .undef,
                       sizeLt := hlt8, alignPos := hpos8, baseAligned := hba0 } : Block) := by
                  change (m.alloc _ _ _ _ _ _ _ _ _).2.blocks m.nextBlock = _
                  rw [alloc_blocks_eq]; simp
                obtain ⟨blk', hb', _, _, _, hk', _⟩ := writeBytes_blocks_self hmAllocB hwrParamBytes.1
                rw [hb', Option.some.injEq] at hblk; subst hblk; exact hk'
              have hm1_nb : m1'.nextBlock = m.nextBlock + 1 := by
                rw [writeBytes_nextBlock hwrParamBytes.1]; exact hnbAlloc
              have hreadParam : Sem.readVal baseProg.tags m1' bParam 0 (CTy.ptr (CTy.ptr (.typedef tag (.structTy tag)))) = some (.ptr ob ooff) :=
                hwrParamBytes.2
              have hlookP : ((pName, bParam, CTy.ptr (CTy.ptr (.typedef tag (.structTy tag)))) :: versionEnv).lookup pName =
                  some (bParam, CTy.ptr (CTy.ptr (.typedef tag (.structTy tag)))) := by
                simp
              have hlookCalloc : ((pName, bParam, CTy.ptr (CTy.ptr (.typedef tag (.structTy tag)))) :: versionEnv).lookup "calloc" = none := by
                simp [List.lookup, beq_false_of_ne hpNe1.symm]
              have hlookNomem : ((pName, bParam, CTy.ptr (CTy.ptr (.typedef tag (.structTy tag)))) :: versionEnv).lookup "NGHTTP2_ERR_NOMEM" = none := by
                simp [List.lookup, beq_false_of_ne hpNe2.symm]
              refine WP.of_det rfl ?_
              refine WP.of_det rfl ?_
              refine WP.of_det rfl ?_
              refine WP.of_det rfl ?_
              refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookP, hreadParam, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
              refine WP.of_det rfl ?_
              refine WP.of_det rfl ?_
              refine WP.of_det rfl ?_
              have hprotoCalloc' : baseProg.fnProtos "calloc" = some (.ptr .void, [sizeTy, sizeTy], false) := hprotoCalloc
              have henumCalloc' : enumConst? baseProg.tags "calloc" = none := enumConst_calloc
              refine WP.of_exprPure (by unfold stepExprPure; simp [hlookCalloc, henumCalloc', hprotoCalloc']; exact ⟨rfl, rfl, rfl⟩) ?_
              refine WP.of_det rfl ?_
              refine WP.of_det rfl ?_
              refine WP.of_det rfl ?_
              refine WP.of_det rfl ?_ -- paren around sizeOfTy
              have hszSty' : sizeofTy baseProg.tags (.typedef tag (.structTy tag)) = sz := hszSty
              refine WP.of_exprPure (by unfold stepExprPure; simp [hszSty']; exact ⟨rfl, rfl, rfl⟩) ?_
              have hcoCal : coerceCallArgs m1' [sizeTy, sizeTy] false
                  [(.int .i32 1#32, .int .i32), (.int .u64 (BitVec.ofNat 64 sz), .int .u64)] =
                  some [.int .u64 (BitVec.ofNat 64 1), .int .u64 (BitVec.ofNat 64 sz)] := by
                simp [sizeTy, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast,
                  IntKind.signed, IntKind.bits]
                have hszLt : (sz : Int) < 18446744073709551616 := by rw [ptrDiffLimit_val] at hlim; omega
                rw [Int.emod_eq_of_lt (by omega) hszLt]
                rfl
              refine WP.of_call_ext rfl hfnCalloc rfl hcoCal ?_ ?_
              · intro hub
                rw [ng2Ext_mem_calloc] at hub
                exact hub ⟨_, _, _, Libc.ExtOk.calloc_null 1 sz m1' os⟩
              · intro rvC m2 os2 he
                rw [ng2Ext_mem_calloc] at he
                obtain ⟨rfl, hcal⟩ := extOk_calloc_inv he
                rcases hcal with ⟨_, _, _, rfl, hm2eq⟩ | ⟨kC, nC, hszC, baseC, hbaC, bid, haEq, rfl, hallocC⟩
                · -- Branch 1: calloc returned NULL
                  subst m2
                  have hob1 : m1'.blocks ob = some oblk := (hm1_blocks ob hbParam_ne_ob).trans hob
                  obtain ⟨m3, hw3⟩ := writeVal_ptr_some_of_cell (el := sty) hob1 horw hoin hoal (Or.inl rfl)
                  have hw3Bytes : m1'.writeBytes ob ooff Mem.encodeNull = some m3 ∧
                      Sem.readVal linked.tags m3 ob ooff pty = some .null := by
                    rcases writeVal_ptr_writeBytes (tags := linked.tags) (el := sty) (Or.inl rfl) hw3 with
                      ⟨_, hwb, hrd⟩ | ⟨_, _, hc, _, _⟩
                    · exact ⟨hwb, hrd⟩
                    · cases hc
                  have hm3_bParam_stk : ∀ blk, m3.blocks bParam = some blk → blk.kind = .stack := by
                    intro blk hblk
                    rw [writeBytes_blocks_ne hw3Bytes.1 hbParam_ne_ob.symm] at hblk
                    exact hm1_bParam_stk blk hblk
                  have hreadParam3 : Sem.readVal baseProg.tags m3 bParam 0 (CTy.ptr (CTy.ptr (.typedef tag (.structTy tag)))) = some (.ptr ob ooff) :=
                    Sem.readVal_of_blocks_eq hreadParam (writeBytes_blocks_ne hw3Bytes.1 hbParam_ne_ob.symm)
                  have hreadOut3 : Sem.readVal baseProg.tags m3 ob ooff (CTy.ptr (.typedef tag (.structTy tag))) = some .null :=
                    hw3Bytes.2
                  have hw3' : Sem.writeVal m1' ob ooff (CTy.ptr (.typedef tag (.structTy tag))) .null = some m3 := hw3
                  refine WP.of_exprPure (stepExprPure_assignEq (writePlace_rval rfl hw3')) ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookP, hreadParam3, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
                  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hreadOut3, CTy.decay, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
                  refine WP.of_det rfl ?_ -- binLhsF
                  refine WP.of_det rfl ?_ -- paren around cast
                  refine WP.of_det rfl ?_ -- cast
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  have henumNomem' : enumConst? baseProg.tags "NGHTTP2_ERR_NOMEM" = some (-901) := enumConst_nomem
                  refine WP.of_exprPure (by unfold stepExprPure; simp [hlookNomem, henumNomem']; exact ⟨rfl, rfl, rfl⟩) ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.ret ⟨BitVec.ofInt 32 (-901), rfl, Or.inl ?_⟩
                  simp only [freeStack_nil]
                  refine ⟨by decide, ⟨ob, ooff, rfl, ?_⟩, ?_⟩
                  · rw [← readVal_ptr_eq_void (el := sty)]
                    exact Sem.readVal_of_blocks_eq hw3Bytes.2 (by rw [freeStack_singleton_blocks _ _ _ hm3_bParam_stk]; simp [hbParam_ne_ob])
                  · intro k hkOb
                    have hneOb : k ≠ ob := fun heq => hkOb (by subst heq; rfl)
                    rw [freeStack_singleton_blocks _ _ _ hm3_bParam_stk]
                    by_cases hkb : k = bParam
                    · subst hkb; simp only [↓reduceIte]; exact (m.fresh m.nextBlock (Nat.le_refl _)).symm
                    · simp only [hkb, ↓reduceIte]
                      rw [writeBytes_blocks_ne hw3Bytes.1 hneOb, hm1_blocks k hkb]
                · -- Branch 2: calloc succeeded
                  injection haEq with ha1 ha23
                  injection ha1 with _ hkBV
                  injection ha23 with ha2
                  injection ha2 with _ hnBV
                  have hmulSz : kC * nC = sz := calloc_mul_eq hpos hlim hszC hkBV.symm hnBV.symm
                  have hbidEq : bid = m1'.nextBlock := by
                    unfold Mem.alloc at hallocC; injection hallocC with h1 _; exact h1.symm
                  have hbidNeOb : ob ≠ bid := by
                    intro heq; subst heq; rw [hbidEq, hm1_nb] at hob
                    exact absurd hob (by rw [m.fresh _ (Nat.le_succ _)]; simp)
                  have hbidNeParam : bid ≠ bParam := by
                    show bid ≠ m.nextBlock; rw [hbidEq, hm1_nb]; exact Nat.succ_ne_self m.nextBlock
                  have hm2_blocks : ∀ k, k ≠ bid → m2.blocks k = m1'.blocks k := by
                    intro k hk
                    have h2 := congrArg (fun p => p.2.blocks k) hallocC
                    rw [alloc_blocks_eq] at h2
                    simp only [← hbidEq, hk, ↓reduceIte] at h2
                    exact h2.symm
                  have hm2_bid : m2.blocks bid = some {
                      size := kC * nC, align := 16, perm := .rw, kind := .heap, baseAddr := baseC,
                      bytes := fun _ => .byte 0, sizeLt := hszC, alignPos := by decide, baseAligned := hbaC } := by
                    have h2 := congrArg (fun p => p.2.blocks bid) hallocC
                    rw [alloc_blocks_eq] at h2
                    simp only [← hbidEq, ↓reduceIte] at h2
                    exact h2.symm
                  have hob2 : m2.blocks ob = some oblk := (hm2_blocks ob hbidNeOb).trans ((hm1_blocks ob hbParam_ne_ob).trans hob)
                  obtain ⟨m3, hw3⟩ := writeVal_ptr_some_of_cell (el := sty) hob2 horw hoin hoal (Or.inr ⟨bid, 0, rfl⟩)
                  have hw3Bytes : m2.writeBytes ob ooff (Mem.encodePtr bid 0) = some m3 ∧
                      Sem.readVal linked.tags m3 ob ooff pty = some (.ptr bid 0) := by
                    rcases writeVal_ptr_writeBytes (tags := linked.tags) (el := sty) (Or.inr ⟨bid, 0, rfl⟩) hw3 with
                      ⟨hc, _, _⟩ | ⟨bp, po, heq, hwb, hrd⟩
                    · cases hc
                    · injection heq with h1 h2; subst h1 h2; exact ⟨hwb, hrd⟩
                  have hm3_bParam_stk : ∀ blk, m3.blocks bParam = some blk → blk.kind = .stack := by
                    intro blk hblk
                    rw [writeBytes_blocks_ne hw3Bytes.1 hbParam_ne_ob.symm, hm2_blocks bParam hbidNeParam.symm] at hblk
                    exact hm1_bParam_stk blk hblk
                  have hreadParam3 : Sem.readVal baseProg.tags m3 bParam 0 (CTy.ptr (CTy.ptr (.typedef tag (.structTy tag)))) = some (.ptr ob ooff) :=
                    Sem.readVal_of_blocks_eq hreadParam ((writeBytes_blocks_ne hw3Bytes.1 hbParam_ne_ob.symm).trans (hm2_blocks bParam hbidNeParam.symm))
                  have hreadOut3 : Sem.readVal baseProg.tags m3 ob ooff (CTy.ptr (.typedef tag (.structTy tag))) = some (.ptr bid 0) :=
                    hw3Bytes.2
                  have hw3' : Sem.writeVal m2 ob ooff (CTy.ptr (.typedef tag (.structTy tag))) (.ptr bid 0) = some m3 := hw3
                  refine WP.of_exprPure (stepExprPure_assignEq (writePlace_rval rfl hw3')) ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookP, hreadParam3, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
                  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hreadOut3, CTy.decay, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
                  refine WP.of_det rfl ?_ -- binLhsF
                  refine WP.of_det rfl ?_ -- paren around cast
                  refine WP.of_det rfl ?_ -- cast
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.of_det rfl ?_
                  refine WP.ret ⟨0#32, rfl, Or.inr ?_⟩
                  simp only [freeStack_nil]
                  let blkNew : Block :=
                    { size := kC * nC, align := 16, perm := .rw, kind := .heap,
                      baseAddr := baseC, bytes := fun _ => .byte 0, sizeLt := hszC,
                      alignPos := by decide, baseAligned := hbaC }
                  refine ⟨rfl, bid, blkNew, ⟨ob, ooff, rfl, ?_⟩, ?_, ?_, rfl, rfl, ?_, rfl, (fun _ _ => rfl), ?_⟩
                  · rw [← readVal_ptr_eq_void (el := sty)]
                    exact Sem.readVal_of_blocks_eq hw3Bytes.2 (by rw [freeStack_singleton_blocks _ _ _ hm3_bParam_stk]; simp [hbParam_ne_ob])
                  · rw [hbidEq, hm1_nb]; exact m.fresh _ (Nat.le_succ _)
                  · rw [freeStack_singleton_blocks _ _ _ hm3_bParam_stk]; simp only [hbidNeParam, ↓reduceIte]
                    rw [writeBytes_blocks_ne hw3Bytes.1 hbidNeOb.symm, hm2_bid]
                  · exact hmulSz.trans hsz.symm
                  · intro k hkBid hkOb
                    have hneOb : k ≠ ob := fun heq => hkOb (by subst heq; rfl)
                    rw [freeStack_singleton_blocks _ _ _ hm3_bParam_stk]
                    by_cases hkb : k = bParam
                    · subst hkb; simp only [↓reduceIte]; exact (m.fresh m.nextBlock (Nat.le_refl _)).symm
                    · simp only [hkb, ↓reduceIte]
                      rw [writeBytes_blocks_ne hw3Bytes.1 hneOb, hm2_blocks k hkBid, hm1_blocks k hkb]
          · cases hpush
        · cases hpush
      · cases hpush
  obtain ⟨hsafeR, hpostR⟩ := WP.adequacy hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s := by
    have hctCal : CalleeTerminates linked strict Libc.ExtStep "calloc" :=
      calleeTerminates_ext hfnCalloc (libcExtStep_total "calloc")
    refine terminatesSafely_of_safe_call (fun g => g == "calloc") hd hfn rfl ?_ ?_ ?_ ?_ hsafe
    · intro p hp; simp at hp; subst hp; exact beq_false_of_ne hpNe1
    · intro sym hsym; simp at hsym; subst hsym; exact hcallocLookup
    · intro g hg; simp at hg; subst hg; exact enumConst_calloc
    · intro g hg; simp at hg; subst hg; exact hctCal
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨r, rfl, haop⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  have hfr := framePreserved_of_allocOutPost haop
  exact ⟨⟨r, rfl⟩, haop, hfr, globalsKept_of_framePreserved_allocWrites kept hdisj hfr⟩

/-- Reusable `Goal.safety` proof for both `nghttp2_session_callbacks_del` and `nghttp2_option_del`! -/
theorem free_del_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {fnName tag pName : String} {fn : FnDef}
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {pVal : Val}
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (.void, [.ptr (.typedef tag (.structTy tag))], false))
    (hfnDef : fn = {
      name := fnName
      retTy := .void
      params := [{ name := pName, ty := .ptr (.typedef tag (.structTy tag)) }]
      variadic := false
      body := .block [.expr (.call (.var "free") [.var pName])]
    })
    (hpNe : pName ≠ "free")
    (hpre : FreePre (LibGlobals os0.errnoBlk m0) m pVal) :
    ∃ s, callState prog env m os fnName [pVal] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy .void rv ∧
        (match rv with | .void => FreePost m m' pVal | _ => False) ∧
        FramePreserved m m' (writes [pVal]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  subst hfnDef
  have hcall : ∃ s, callState linked versionEnv m os fnName [pVal] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  let pty := CTy.ptr (.typedef tag (.structTy tag))
  have hfnFree : linked.fns "free" = none := linked_fns_free
  have hprotoFree : linked.fnProtos "free" = some (.void, [.ptr .void], false) := rfl
  have hfreeLookup : versionEnv.lookup "free" = none := rfl
  have hstatFn : linked.fnStatics fnName = [] := rfl
  have hszP : max 1 (sizeofTy baseProg.tags (.ptr (.typedef tag (.structTy tag)))) = 8 := by
    rw [sizeofTy_scalar baseProg.tags (rfl : scalarKind? (.ptr (.typedef tag (.structTy tag))) = some .ptr)]; rfl
  have halP : max 1 (alignofTy baseProg.tags (.ptr (.typedef tag (.structTy tag)))) = 8 := by
    rw [alignofTy_scalar baseProg.tags (rfl : scalarKind? (.ptr (.typedef tag (.structTy tag))) = some .ptr)]; rfl
  have hd : stepDet linked strict s = some (.callFn fnName (.fnPtr .void [pty] false)
      [(pVal, .void)] [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs
    rcases hpre with rfl | ⟨_, _, rfl, _, _, _⟩ <;> rfl
  have hco : coerceCallArgs m [pty] false [(pVal, .void)] = some [pVal] := by
    rcases hpre with rfl | ⟨_, _, rfl, _, _, _⟩ <;> rfl
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ => rv = .void ∧ FreePost m m' pVal) := by
    intro n
    refine wp_of_call_internal hd hfn hco ?_ ?_
    · have h1 : (8 : Nat) < ptrDiffLimit := by decide
      have h2 : (0 : Nat) < 8 := by decide
      have h3 : (0 : UInt64).toNat % 8 = 0 := by decide
      let blk0 : Block := { size := 8, align := 8, perm := .rw, kind := .stack, baseAddr := 0,
                            bytes := fun _ => .undef, sizeLt := h1, alignPos := h2, baseAligned := h3 }
      have hwrP : ∃ m1, Sem.writeVal
          (m.alloc 8 8 .rw .stack 0 (fun _ => .undef) h1 h2 h3).2
          m.nextBlock 0 pty.stripConst pVal = some m1 := by
        refine writeVal_ptr_some_of_cell (blk := blk0) (el := .typedef tag (.structTy tag))
          (by rw [alloc_blocks_eq]; simp [blk0]) rfl
          rfl rfl ?_
        rcases hpre with rfl | ⟨b, _, rfl, _, _, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b, 0, rfl⟩
      obtain ⟨m1, hm1⟩ := hwrP
      refine ⟨(pName, m.nextBlock, pty) :: versionEnv, [m.nextBlock], m1, ?_⟩
      unfold pushCallParams
      simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.nil_append]
      rw [hszP, halP]
      simp only [h1, h2, h3, ↓reduceDIte]
      have hfst : (m.alloc 8 8 .rw .stack 0 (fun _ => .undef) h1 h2 h3).1 = m.nextBlock := rfl
      rw [hfst]
      exact (by rw [hm1] : (Sem.writeVal _ m.nextBlock 0 pty.stripConst pVal).bind _ = _)
    · intro base callEnv callBlks m1 hpush
      unfold pushCallParams at hpush
      simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.nil_append] at hpush
      rw [hszP, halP] at hpush
      split at hpush
      · next hlt8 =>
        split at hpush
        · next hpos8 =>
          split at hpush
          · next hba0 =>
            let mAlloc := (m.alloc 8 8 .rw .stack (base 0) (fun _ => .undef) hlt8 hpos8 hba0).2
            let bParam := m.nextBlock
            have hfst' : (m.alloc 8 8 .rw .stack (base 0) (fun _ => .undef) hlt8 hpos8 hba0).1 = bParam := rfl
            rw [hfst'] at hpush
            cases hwrParam : Sem.writeVal mAlloc bParam 0 pty.stripConst pVal with
            | none =>
              have hwrParam' : Sem.writeVal mAlloc bParam 0 (CTy.ptr (.typedef tag (.structTy tag))).stripConst pVal = none := hwrParam
              rw [hwrParam'] at hpush; cases hpush
            | some m1' =>
              have hwrParam' : Sem.writeVal mAlloc bParam 0 (CTy.ptr (.typedef tag (.structTy tag))).stripConst pVal = some m1' := hwrParam
              rw [hwrParam'] at hpush
              simp only [Option.bind_some, pushCallParams, Option.some.injEq, Prod.mk.injEq] at hpush
              obtain ⟨rfl, rfl, hm1eq⟩ := hpush
              subst m1
              have hpValShape : pVal = .null ∨ ∃ bp po, pVal = .ptr bp po := by
                rcases hpre with rfl | ⟨b, _, rfl, _, _, _⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨b, 0, rfl⟩
              have hwrBytes : (∃ bs, mAlloc.writeBytes bParam 0 bs = some m1') ∧
                  Sem.readVal linked.tags m1' bParam 0 pty = some pVal := by
                rcases writeVal_ptr_writeBytes (tags := linked.tags) (el := .typedef tag (.structTy tag)) hpValShape hwrParam with
                  ⟨rfl, hwb, hrd⟩ | ⟨bp, po, rfl, hwb, hrd⟩
                · exact ⟨⟨_, hwb⟩, hrd⟩
                · exact ⟨⟨_, hwb⟩, hrd⟩
              obtain ⟨bsP, hwbP⟩ := hwrBytes.1
              have hm1_blocks : ∀ k, k ≠ bParam → m1'.blocks k = m.blocks k := by
                intro k hk; rw [writeBytes_blocks_ne hwbP hk]; change (m.alloc _ _ _ _ _ _ _ _ _).2.blocks k = _
                rw [alloc_blocks_eq]; simp [bParam] at hk; simp [hk]
              have hm1_bParam_stk : ∀ blk, m1'.blocks bParam = some blk → blk.kind = .stack := by
                intro blk hblk
                have hmAllocB : mAlloc.blocks bParam = some
                    ({ size := 8, align := 8, perm := .rw, kind := .stack,
                       baseAddr := base 0, bytes := fun _ => .undef,
                       sizeLt := hlt8, alignPos := hpos8, baseAligned := hba0 } : Block) := by
                  change (m.alloc _ _ _ _ _ _ _ _ _).2.blocks m.nextBlock = _
                  rw [alloc_blocks_eq]; simp
                obtain ⟨blk', hb', _, _, _, hk', _⟩ := writeBytes_blocks_self hmAllocB hwbP
                rw [hb', Option.some.injEq] at hblk; subst hblk; exact hk'
              have hreadParam : Sem.readVal baseProg.tags m1' bParam 0 (CTy.ptr (.typedef tag (.structTy tag))) = some pVal :=
                hwrBytes.2
              have hlookP : ((pName, bParam, CTy.ptr (.typedef tag (.structTy tag))) :: versionEnv).lookup pName =
                  some (bParam, CTy.ptr (.typedef tag (.structTy tag))) := by
                simp
              have hlookFree : ((pName, bParam, CTy.ptr (.typedef tag (.structTy tag))) :: versionEnv).lookup "free" = none := by
                simp [List.lookup, beq_false_of_ne hpNe.symm]
              refine WP.of_det rfl ?_
              refine WP.of_det rfl ?_
              refine WP.of_det rfl ?_
              have hprotoFree' : baseProg.fnProtos "free" = some (.void, [.ptr .void], false) := hprotoFree
              have henumFree' : enumConst? baseProg.tags "free" = none := enumConst_free
              refine WP.of_exprPure (by unfold stepExprPure; simp [hlookFree, henumFree', hprotoFree']; exact ⟨rfl, rfl, rfl⟩) ?_
              refine WP.of_det rfl ?_
              refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookP, hreadParam, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
              have hcoFr : coerceCallArgs m1' [.ptr .void] false [(pVal, pty.decay)] = some [pVal] := by
                rcases hpre with rfl | ⟨_, _, rfl, _, _, _⟩ <;> rfl
              refine WP.of_call_ext (by rcases hpre with rfl | ⟨_, _, rfl, _, _, _⟩ <;> rfl) hfnFree rfl hcoFr ?_ ?_
              · intro hub
                rw [ng2ExtNoAlloc_mem_free] at hub
                rcases hpre with rfl | ⟨b, blk, rfl, _, hb, hkind⟩
                · exact hub ⟨_, _, _, Libc.ExtOk.free_null m1' os⟩
                · have hne : b ≠ bParam := by
                    intro heq; subst heq; exact absurd hb (by rw [m.fresh m.nextBlock (Nat.le_refl _)]; simp)
                  have hb1 : m1'.blocks b = some blk := (hm1_blocks b hne).trans hb
                  have hfr1 : ∃ m2, m1'.free b = some m2 := by
                    unfold Mem.free; rw [hb1]; simp [hkind]
                  obtain ⟨m2, hm2⟩ := hfr1
                  exact hub ⟨_, _, _, Libc.ExtOk.free_ok b m1' m2 os hm2⟩
              · intro rvF m2 os2 he
                rw [ng2ExtNoAlloc_mem_free] at he
                obtain ⟨rfl, rfl, hfr⟩ := extOk_free_inv he
                refine WP.of_det rfl ?_
                refine WP.of_det rfl ?_
                refine WP.of_det rfl ?_
                refine WP.of_det rfl ?_
                refine WP.ret ⟨rfl, ?_⟩
                have hfsNil1 : m2.freeStack [] = m2 := freeStack_nil m2
                have hfsNil2 : (m2.freeStack [bParam]).freeStack [] = m2.freeStack [bParam] := freeStack_nil _
                rw [hfsNil1, hfsNil2]
                rcases hfr with ⟨hnull, rfl⟩ | ⟨b, hptr, hfree⟩
                · injection hnull with hpEq; subst hpEq
                  refine ⟨fun _ k => ?_, fun _ hc => by cases hc⟩
                  rw [freeStack_singleton_blocks _ _ _ hm1_bParam_stk]
                  by_cases hkb : k = bParam
                  · subst hkb; simp only [↓reduceIte]; exact (m.fresh m.nextBlock (Nat.le_refl _)).symm
                  · simp [hkb, hm1_blocks k hkb]
                · injection hptr with hpEq; subst hpEq
                  have hneB : b ≠ bParam := by
                    rcases hpre with hc | ⟨b', blk, heq, _, hb, _⟩
                    · cases hc
                    · injection heq with h1 _; subst h1
                      intro heq2; subst heq2; exact absurd hb (by rw [m.fresh m.nextBlock (Nat.le_refl _)]; simp)
                  have hm2_free : m2.blocks b = none ∧ ∀ k, k ≠ b → m2.blocks k = m1'.blocks k := by
                    unfold Mem.free at hfree
                    split at hfree
                    · split at hfree
                      · injection hfree with hm2; subst hm2
                        refine ⟨by simp, fun k hk => by simp [hk]⟩
                      · cases hfree
                    · cases hfree
                  have hm2_bParam_stk : ∀ blk, m2.blocks bParam = some blk → blk.kind = .stack := by
                    intro blk hblk; rw [hm2_free.2 bParam hneB.symm] at hblk; exact hm1_bParam_stk blk hblk
                  refine ⟨(fun hc => by cases hc), fun b' heq => ?_⟩
                  injection heq with hbEq _; subst hbEq
                  refine ⟨?_, fun k hk => ?_⟩
                  · rw [freeStack_singleton_blocks _ _ _ hm2_bParam_stk]; simp [hneB, hm2_free.1]
                  · rw [freeStack_singleton_blocks _ _ _ hm2_bParam_stk]
                    by_cases hkb : k = bParam
                    · subst hkb; simp only [↓reduceIte]; exact (m.fresh m.nextBlock (Nat.le_refl _)).symm
                    · simp [hkb, hm2_free.2 k hk, hm1_blocks k hkb]
          · cases hpush
        · cases hpush
      · cases hpush
  obtain ⟨hsafeR, hpostR⟩ := WP.adequacy hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s := by
    have hctFree : CalleeTerminates linked strict Libc.ExtStep "free" :=
      calleeTerminates_ext hfnFree (libcExtStep_total "free")
    refine terminatesSafely_of_safe_call (fun g => g == "free") hd hfn rfl ?_ ?_ ?_ ?_ hsafe
    · intro p hp; simp at hp; subst hp; exact beq_false_of_ne hpNe
    · intro sym hsym; simp at hsym; subst hsym; exact hfreeLookup
    · intro g hg; simp at hg; subst hg; exact enumConst_free
    · intro g hg; simp at hg; subst hg; exact hctFree
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨rfl, hfp⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  have hpre' : FreePre (fun _ => False) m pVal := by
    rcases hpre with rfl | ⟨b, blk, rfl, _, hb, hkind⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, blk, rfl, fun h => h, hb, hkind⟩
  exact ⟨rfl, hfp, framePreserved_of_freePost hpre' hfp, globalsKept_of_freePost kept hpre hfp⟩

/-! ## 2. Generic `SepLogic.PCM` Proof for ALL 29 Callback Setters -/

private abbrev cbsTy : CTy := .typedef "nghttp2_session_callbacks" (.structTy "nghttp2_session_callbacks")

private abbrev cbsFields : List (String × CTy) :=
  match callbacksTU.items.find? (fun | .tagDecl false (some "nghttp2_session_callbacks") _ _ _ => true | _ => false) with
  | some (.tagDecl false (some "nghttp2_session_callbacks") _ fs _) => fs
  | _ => []

private theorem cbs_fields_lookup :
    baseProg.tags.lookup "nghttp2_session_callbacks" = some (.structDef cbsFields 1) := rfl

/-- Syntactic check that a C type's size and alignment do not depend on any struct/union tag lookup. -/
def isTagFreeTy : CTy → Bool
  | .void | .int _ | .ptr _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bool | .flt _ | .int128 _ | .vector _ _ => true
  | .const_ t | .typedef _ t | .aligned _ t | .atomic t | .array t _ => isTagFreeTy t
  | _ => false

/-- Structurally-recursive `sizeof` for tag-free types (bypasses `WellFounded.fix` so `rfl` is instant). -/
def tagFreeSize : CTy → Nat
  | .void | .array _ none => 0
  | .int k => k.bytes
  | .ptr _ | .fnPtr _ _ _ => 8
  | .enumTy _ _ => 4
  | .vaList => 24
  | .bool => 1
  | .flt k => k.bytes
  | .int128 _ => 16
  | .vector _ n => n
  | .const_ t | .typedef _ t | .aligned _ t | .atomic t => tagFreeSize t
  | .array t (some n) => n * tagFreeSize t
  | _ => 0

/-- Structurally-recursive `alignof` for tag-free types. -/
def tagFreeAlign : CTy → Nat
  | .void | .bool => 1
  | .int k => k.align
  | .ptr _ | .fnPtr _ _ _ | .vaList => 8
  | .enumTy _ _ => 4
  | .flt k => k.bytes
  | .aligned n _ => n
  | .int128 _ => 16
  | .vector _ n => n
  | .const_ t | .typedef _ t | .atomic t | .array t _ => tagFreeAlign t
  | _ => 1

/-- Structurally-recursive struct size for structs with tag-free fields. -/
def sizeofStructFast (bo align : Nat) : List (String × CTy) → Nat
  | [] => alignUp ((bo + 7) / 8) align
  | (fname, fty) :: rest =>
    let fa := max 1 (tagFreeAlign fty)
    let fsz := tagFreeSize fty
    let start := memberBit bo (if fty.bitWidth?.isSome then fa else fsz) fa fty.bitWidth?
    sizeofStructFast (start + fty.bitWidth?.getD (8 * fsz))
      (if fname == "" && fty.bitWidth?.isSome then align else max align fa) rest

/-- Structurally-recursive struct alignment for structs with tag-free fields. -/
def alignofStructFast : List (String × CTy) → Nat → Nat
  | [], acc => acc
  | (fname, fty) :: rest, acc =>
    alignofStructFast rest (if fname == "" && fty.bitWidth?.isSome then acc else max acc (tagFreeAlign fty))

/-- Structurally-recursive `findStructField` for structs with tag-free fields. -/
def findStructFieldFast (bo : Nat) (target : String) : List (String × CTy) → Option (Nat × CTy)
  | [] => none
  | (fname, fty) :: rest =>
    let fsz := tagFreeSize fty
    let fa := max 1 (tagFreeAlign fty)
    let start := memberBit bo (if fty.bitWidth?.isSome then fa else fsz) fa fty.bitWidth?
    if fname == target then
      some (start / 8, match fty with | .bitField t w _ => .bitField t w (start % 8) | t => t)
    else findStructFieldFast (start + fty.bitWidth?.getD (8 * fsz)) target rest

theorem sizeofAux_alignofAux_tagFree_eq (env : TypeEnv) (fl : Nat) :
    ∀ (ty : CTy), isTagFreeTy ty = true →
      sizeofAux env fl ty = tagFreeSize ty ∧ alignofAux env fl ty = tagFreeAlign ty
  | .void, _ | .int _, _ | .ptr _, _ | .enumTy _ _, _ | .fnPtr _ _ _, _ | .vaList, _ | .bool, _ | .flt _, _ | .int128 _, _ | .vector _ _, _ =>
    ⟨by simp [sizeofAux, tagFreeSize], by simp [alignofAux, tagFreeAlign]⟩
  | .const_ t, htf => by
    simp only [sizeofAux, alignofAux, tagFreeSize, tagFreeAlign]
    exact sizeofAux_alignofAux_tagFree_eq env fl t htf
  | .typedef _ t, htf => by
    simp only [sizeofAux, alignofAux, tagFreeSize, tagFreeAlign]
    exact sizeofAux_alignofAux_tagFree_eq env fl t htf
  | .aligned _ t, htf => by
    simp only [sizeofAux, alignofAux, tagFreeSize, tagFreeAlign]
    exact ⟨(sizeofAux_alignofAux_tagFree_eq env fl t htf).1, trivial⟩
  | .atomic t, htf => by
    simp only [sizeofAux, alignofAux, tagFreeSize, tagFreeAlign]
    exact sizeofAux_alignofAux_tagFree_eq env fl t htf
  | .array t none, htf => by
    simp only [sizeofAux, alignofAux, tagFreeSize, tagFreeAlign]
    exact ⟨trivial, (sizeofAux_alignofAux_tagFree_eq env fl t htf).2⟩
  | .array t (some n), htf => by
    simp only [sizeofAux, alignofAux, tagFreeSize, tagFreeAlign]
    exact ⟨congrArg (n * ·) (sizeofAux_alignofAux_tagFree_eq env fl t htf).1,
           (sizeofAux_alignofAux_tagFree_eq env fl t htf).2⟩
  | .structTy _, htf | .unionTy _, htf | .anonStruct _, htf | .anonUnion _, htf | .bitField _ _ _, htf =>
    by cases htf

theorem sizeofTy_struct_eq_fast {env : TypeEnv} {tag : String} {fs : List (String × CTy)} {a : Nat}
    (hlook : env.lookup tag = some (.structDef fs a))
    (hall : fs.all (fun p => isTagFreeTy p.2) = true) :
    sizeofTy env (.structTy tag) = sizeofStructFast 0 a fs := by
  have hgo : ∀ (bo al : Nat) (l : List (String × CTy)),
      (∀ p ∈ l, isTagFreeTy p.2 = true) →
      sizeofStructFields env env.length bo al l = sizeofStructFast bo al l := by
    intro bo al l
    induction l generalizing bo al with
    | nil => intro _; simp [sizeofStructFields, sizeofStructFast]
    | cons hd tl ih =>
      intro hmem
      have ⟨hsz, hal⟩ := sizeofAux_alignofAux_tagFree_eq env env.length hd.2 (hmem hd (List.Mem.head _))
      unfold sizeofStructFields sizeofStructFast
      rw [hsz, hal]
      exact ih _ _ (fun p hp => hmem p (List.Mem.tail _ hp))
  unfold sizeofTy sizeofAux
  simp only [hlook]
  exact hgo 0 a fs (fun p hp => List.all_eq_true.mp hall p hp)

theorem alignofTy_struct_eq_fast {env : TypeEnv} {tag : String} {fs : List (String × CTy)} {a : Nat}
    (hlook : env.lookup tag = some (.structDef fs a))
    (hall : fs.all (fun p => isTagFreeTy p.2) = true) :
    alignofTy env (.structTy tag) = alignofStructFast fs a := by
  have hgo : ∀ (al : Nat) (l : List (String × CTy)),
      (∀ p ∈ l, isTagFreeTy p.2 = true) →
      alignofFields env env.length l al = alignofStructFast l al := by
    intro al l
    induction l generalizing al with
    | nil => intro _; simp [alignofFields, alignofStructFast]
    | cons hd tl ih =>
      intro hmem
      have ⟨_, hal⟩ := sizeofAux_alignofAux_tagFree_eq env env.length hd.2 (hmem hd (List.Mem.head _))
      unfold alignofFields alignofStructFast
      rw [hal]
      exact ih _ (fun p hp => hmem p (List.Mem.tail _ hp))
  unfold alignofTy alignofAux
  simp only [hlook]
  exact hgo a fs (fun p hp => List.all_eq_true.mp hall p hp)

theorem findStructField_eq_fast {env : TypeEnv} {fs : List (String × CTy)}
    (hall : fs.all (fun p => isTagFreeTy p.2) = true) (fld : String) :
    findStructField env 0 fld fs = findStructFieldFast 0 fld fs := by
  have hgo : ∀ (bo : Nat) (l : List (String × CTy)),
      (∀ p ∈ l, isTagFreeTy p.2 = true) →
      findStructField env bo fld l = findStructFieldFast bo fld l := by
    intro bo l
    induction l generalizing bo with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hmem
      have ⟨hsz, hal⟩ := sizeofAux_alignofAux_tagFree_eq env (env.length + 1) hd.2 (hmem hd (List.Mem.head _))
      have hsz' : sizeofTy env hd.2 = tagFreeSize hd.2 := hsz
      have hal' : alignofTy env hd.2 = tagFreeAlign hd.2 := hal
      unfold findStructField findStructFieldFast
      rw [hsz', hal']
      dsimp only
      by_cases hfn : (hd.1 == fld) = true
      · simp [hfn]; rfl
      · simp only [hfn]
        exact ih _ (fun p hp => hmem p (List.Mem.tail _ hp))
  exact hgo 0 fs (fun p hp => List.all_eq_true.mp hall p hp)

theorem fieldLayout_struct_eq_fast {env : TypeEnv} {tag : String} {fs : List (String × CTy)} {a : Nat}
    (hlook : env.lookup tag = some (.structDef fs a))
    (hall : fs.all (fun p => isTagFreeTy p.2) = true) (fld : String) :
    fieldLayout? env (.structTy tag) fld = findStructFieldFast 0 fld fs := by
  unfold fieldLayout?; simp only [CTy.unqual, hlook]; exact findStructField_eq_fast hall fld

theorem fieldLayout_anonStruct_eq_fast {env : TypeEnv} {fs : List (String × CTy)}
    (hall : fs.all (fun p => isTagFreeTy p.2) = true) (fld : String) :
    fieldLayout? env (.anonStruct fs) fld = findStructFieldFast 0 fld fs := by
  unfold fieldLayout?; simp only [CTy.unqual]; exact findStructField_eq_fast hall fld

private theorem cbs_size : sizeofTy baseProg.tags (.structTy "nghttp2_session_callbacks") = 232 :=
  (sizeofTy_struct_eq_fast cbs_fields_lookup rfl).trans (by decide +kernel)

private theorem cbs_size_typedef : sizeofTy baseProg.tags cbsTy = 232 := by
  unfold cbsTy sizeofTy; rw [sizeofAux]; exact cbs_size

private theorem cbs_align : alignofTy baseProg.tags (.structTy "nghttp2_session_callbacks") = 8 :=
  (alignofTy_struct_eq_fast cbs_fields_lookup rfl).trans (by decide +kernel)

private theorem cbs_fieldLayout_eq (fld : String) :
    fieldLayout? linked.tags (.structTy "nghttp2_session_callbacks") fld =
      findStructFieldFast 0 fld cbsFields :=
  fieldLayout_struct_eq_fast cbs_fields_lookup rfl fld

private def cbSetterSpec (tags : TypeEnv) (cbTy : CTy) (foff : Nat) : PCMFnSpec where
  paramTys := [.ptr cbsTy, cbTy]
  retTy := .void
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    let (b, o, cb) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), cb] ∧ o + foff < ptrDiffLimit ∧
      (cb = .null ∨ ∃ sym, cb = .fnPtr sym)⌝ ∗
    PointsToAny tags b (o + foff) cbTy
  post := fun g _ rv =>
    let (b, o, cb) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b (o + foff) cbTy cb

private theorem cb_setter_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fnName p2 fld : String} {cbTy rty : CTy} {ptys : List CTy} {va : Bool} {foff : Nat}
    (hpNe : p2 ≠ "cbs")
    (hcbUnq : cbTy.unqual = .fnPtr rty ptys va)
    (hnc : cbTy.isConst = false)
    (hfl : fieldLayout? prog.tags (.structTy "nghttp2_session_callbacks") fld = some (foff, cbTy)) :
    PCMBodyValid prog cfg ext n fnName {
      name := fnName
      retTy := .void
      params := [{ name := "cbs", ty := .ptr cbsTy }, { name := p2, ty := cbTy }]
      variadic := false
      body := .block [.expr (.assign .eq (.arrow (.var "cbs") fld) (.var p2))]
    } (cbSetterSpec prog.tags cbTy foff) := by
  have hsk : scalarKind? cbTy = some .fn := by simp [scalarKind?, hcbUnq]
  refine PCMBodyValid.enter_explicit
    [{ name := "cbs", ty := .ptr cbsTy }, { name := p2, ty := cbTy }]
    .void (.block [.expr (.assign .eq (.arrow (.var "cbs") fld) (.var p2))])
    (cbSetterSpec prog.tags cbTy foff).pre (cbSetterSpec prog.tags cbTy foff).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, cbsTy, hcbUnq]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨b, o, cb⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    ParamSlots, cbSetterSpec] at hSt ⊢
  obtain ⟨⟨hargs, _hlim, hcbVal⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  subst a1; subst a2
  have hfl' : fieldLayout? prog.tags cbsTy fld = some (foff, cbTy) := by
    simpa [fieldLayout?, CTy.unqual, cbsTy] using hfl
  have hcbCast : castVal m1 cbTy cb = some cb := by
    unfold castVal; rw [hcbUnq]
    rcases hcbVal with rfl | ⟨sym, rfl⟩ <;> rfl
  have hcbEnc : ∃ bs, encodeTyped? cbTy cb = some bs := by
    rcases hcbVal with rfl | ⟨sym, rfl⟩
    · exact ⟨Mem.encodeNull, by simp [encodeTyped?, hsk, encodeScalar?]⟩
    · exact ⟨Mem.encodeFnPtr sym, by simp [encodeTyped?, hsk, encodeScalar?]⟩
  obtain ⟨bsCb, hbsCb⟩ := hcbEnc
  have hlookCbs : ((p2, b2, cbTy) :: ("cbs", b1, .ptr cbsTy) :: (prog.fnStatics fnName ++ prog.globalEnv)).lookup "cbs" =
      some (b1, .ptr cbsTy) := by
    simp [List.lookup, beq_false_of_ne hpNe.symm]
  have hlookP2 : ((p2, b2, cbTy) :: ("cbs", b1, .ptr cbsTy) :: (prog.fnStatics fnName ++ prog.globalEnv)).lookup p2 =
      some (b2, cbTy) := by
    simp
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hreadCbs := PCMSt.read_stackSlot rfl (hSt.conseq (by pcm_cancel :
    (StackSlot prog.tags b1 (.ptr cbsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (StackSlot prog.tags b2 cbTy cb ∗ pemp)) ∗ PointsToAny prog.tags b (o + foff) cbTy ⊢
    StackSlot prog.tags b1 (.ptr cbsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (StackSlot prog.tags b2 cbTy cb ∗ PointsToAny prog.tags b (o + foff) cbTy)))
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookCbs, hreadCbs, CTy.unqual, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [CTy.decay, CTy.unqual, hfl']; exact ⟨rfl, rfl, rfl⟩) ?_
  refine WP.of_det rfl ?_
  have hreadP2 := PCMSt.read_stackSlot rfl (hSt.conseq (by pcm_cancel :
    (StackSlot prog.tags b1 (.ptr cbsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (StackSlot prog.tags b2 cbTy cb ∗ pemp)) ∗ PointsToAny prog.tags b (o + foff) cbTy ⊢
    StackSlot prog.tags b2 cbTy cb ∗
      (StackSlot prog.tags b1 (.ptr cbsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ PointsToAny prog.tags b (o + foff) cbTy)))
  refine WP.of_exprPure (by unfold stepExprPure readPlace; simp [hlookP2, hcbUnq, hreadP2, ModSet.conflicts]; exact ⟨rfl, rfl, rfl⟩) ?_
  have hsWrite0 : PCMSt m1 (PointsToAny prog.tags b (o + foff) cbTy ∗
      (StackSlot prog.tags b1 (.ptr cbsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       StackSlot prog.tags b2 cbTy cb)) F := hSt.conseq (by pcm_cancel)
  obtain ⟨m2, hwr2, hsWrite2⟩ := PCMSt.writePointsToAny hsWrite0 rfl hnc hbsCb
  have haddOff : Int64.ofInt ((o : Int).bmod Int64.size) + Int64.ofInt (foff : Int) =
      Int64.ofInt ((o + foff : Nat) : Int) := by
    have hsz64 : (Int64.size : Int) = 18446744073709551616 := rfl
    have hoLt : (o : Int) < 9223372036854775808 := by rw [ptrDiffLimit_val] at _hlim; omega
    have ho : (o : Int).bmod Int64.size = (o : Int) :=
      Int.bmod_eq_of_le (by rw [hsz64]; omega) (by rw [hsz64]; omega)
    rw [ho]
    exact congrArg (fun bv => Int64.ofUInt64 ⟨bv⟩) (by
      change BitVec.ofInt 64 (o : Int) + BitVec.ofInt 64 (foff : Int) = _
      rw [← BitVec.ofInt_add]; congr 1)
  have hwpPlace : writePlace prog.tags m1 b (Int64.ofInt ((o + foff : Nat) : Int)) cbTy (.rval cb cbTy.decay) =
      some (.rval cb cbTy, m2) :=
    writePlace_rval (by simp only [hcbUnq, hcbCast]) hwr2
  refine WP.of_exprPure (by rw [haddOff]; exact stepExprPure_assignEq hwpPlace) ?_
  refine WP.of_det (by rcases hcbVal with rfl | ⟨_, rfl⟩ <;> rfl) ?_
  refine WP.of_det rfl ?_
  have hfsNil : m2.freeStack [] = m2 := freeStack_nil m2
  rw [hfsNil]
  have hsFree : PCMSt m2 (StackSlot prog.tags b2 cbTy cb ∗
      StackSlot prog.tags b1 (.ptr cbsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜Val.void = .void⌝ ∗ PointsToRW prog.tags b (o + foff) cbTy cb)) F := by
    refine hsWrite2.conseq ?_
    refine (by pcm_cancel : PointsToRW prog.tags b (o + foff) cbTy cb ∗
        (StackSlot prog.tags b1 (.ptr cbsTy) (.ptr b (Int64.ofInt (o : Int))) ∗ StackSlot prog.tags b2 cbTy cb) ⊢
      StackSlot prog.tags b2 cbTy cb ∗
        StackSlot prog.tags b1 (.ptr cbsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsToRW prog.tags b (o + foff) cbTy cb).trans ?_
    exact psep_mono_right (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
  have hsPost : PCMSt (m2.freeStack [b2, b1])
      (⌜Val.void = .void⌝ ∗ PointsToRW prog.tags b (o + foff) cbTy cb) F := by
    refine PCMSt.freeStack_step_slot hsFree (fun h1 => ?_)
    refine PCMSt.freeStack_step_slot h1 (fun h2 => ?_)
    exact PCMSt.freeStack_empty h2
  refine WP.of_det rfl ?_
  exact hk .void (m2.freeStack [b2, b1]) os hsPost trivial

/-- One generic `Goal.safety` proof discharging ALL 29 `nghttp2_session_callbacks_set_*` APIs! -/
private theorem cb_setter_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {fnName p2 fld : String} {cbTy rty : CTy} {ptys : List CTy} {va : Bool} {foff : Nat}
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {cbsV cbV : Val}
    (hfn : linked.fns fnName = some {
      name := fnName, retTy := .void,
      params := [{ name := "cbs", ty := .ptr cbsTy }, { name := p2, ty := cbTy }],
      variadic := false,
      body := .block [.expr (.assign .eq (.arrow (.var "cbs") fld) (.var p2))]
    })
    (hproto : linked.fnProtos fnName = some (.void, [.ptr cbsTy, cbTy], false))
    (hpNeB : (p2 == "cbs") = false)
    (hcbUnq : cbTy.unqual = .fnPtr rty ptys va)
    (hnc : cbTy.isConst = false)
    (hfl0 : findStructFieldFast 0 fld cbsFields = some (foff, cbTy))
    (hfit : foff + 8 ≤ 232) (hdvdO : 8 ∣ foff)
    (hneVerB : (fnName == "nghttp2_version") = false)
    (hpre : StructCell prog.tags (LibGlobals os0.errnoBlk m0) m cbsV "nghttp2_session_callbacks")
    (hcbTy : ValHasCTy cbTy cbV) :
    ∃ s, callState prog env m os fnName [cbsV, cbV] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy .void rv ∧
        (match rv with | .void => FieldEq prog.tags m' cbsV "nghttp2_session_callbacks" fld cbV | _ => False) ∧
        FramePreserved m m' (writes [cbsV]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  have hpNe : p2 ≠ "cbs" := fun h => by subst h; simp at hpNeB
  have hneVer : fnName ≠ "nghttp2_version" := fun h => by subst h; simp at hneVerB
  have hfl : fieldLayout? linked.tags (.structTy "nghttp2_session_callbacks") fld = some (foff, cbTy) :=
    (cbs_fieldLayout_eq fld).trans hfl0
  obtain ⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩ := hpre
  have hcbVal : cbV = .null ∨ ∃ sym, cbV = .fnPtr sym := by
    unfold ValHasCTy at hcbTy; rwa [hcbUnq] at hcbTy
  have hsk : scalarKind? cbTy = some .fn := by simp [scalarKind?, hcbUnq]
  have hszF : sizeofTy linked.tags cbTy = 8 := sizeofTy_scalar linked.tags hsk
  have halF : alignofTy linked.tags cbTy = 8 := alignofTy_scalar linked.tags hsk
  obtain ⟨hlo, hhi, hlim, halField⟩ := field_align_bounds_of_structCell hin hal hfl
    (by rw [cbs_size, hszF]; exact hfit) (by rw [cbs_align, halF]; exact Nat.dvd_refl 8)
    (by rw [halF]; exact hdvdO)
  have hoffEq : Int64.ofInt (off.toInt.toNat : Int) = off := int64_ofInt_toInt_toNat hlo
  have hcall : ∃ s, callState linked versionEnv m os fnName [.ptr b off, cbV] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn fnName (.fnPtr .void [.ptr cbsTy, cbTy] false)
      [(.ptr b off, .void), (cbV, .void)] [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs
    rcases hcbVal with rfl | ⟨_, rfl⟩ <;> rfl
  have hcbCast : castVal m cbTy cbV = some cbV := by
    unfold castVal; rw [hcbUnq]; rcases hcbVal with rfl | ⟨_, rfl⟩ <;> rfl
  have h1 : castVal m (.ptr cbsTy) (.ptr b off) = some (.ptr b off) := rfl
  have hco : coerceCallArgs m [.ptr cbsTy, cbTy] false [(.ptr b off, .void), (cbV, .void)] =
      some [.ptr b (Int64.ofInt (off.toInt.toNat : Int)), cbV] := by
    rw [hoffEq]
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1, hcbCast, pure, Pure.pure]
  have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
  have hsInit : PCMSt m (PointsToAny linked.tags b (off.toInt.toNat + foff) cbTy)
      (frameHalfPCM m (writes [.ptr b off])) := by
    have hs := of_frameHalf_disjoint_slices (q := Frac.full) hb (Or.inr hall)
      [(off.toInt.toNat + foff, sizeofTy linked.tags cbTy)]
      ⟨(fun _ h => by cases h), trivial⟩
      (fun p hp => by simp at hp; subst hp; exact hhi)
    refine hs.conseq ?_
    unfold slicesProp
    exact (psep_mono_right (psep_emp_right _).mp).trans (pointsToAny_of_raw_slice hrw halField hhi)
  have hfnValid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n fnName (cbSetterSpec linked.tags cbTy foff) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
      (fun i => cb_setter_body hpNe hcbUnq hnc hfl (n := i)) n
  have hlimF : off.toInt.toNat + foff < ptrDiffLimit := by rw [hszF] at hlim; omega
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (PointsToRW linked.tags b (off.toInt.toNat + foff) cbTy cbV) (frameHalfPCM m (writes [.ptr b off])) ∧
      rv = .void) := by
    intro n
    refine wp_of_callState_void hd (hfnValid n) rfl hco
      (g := (b, off.toInt.toNat, cbV))
      (hsInit.intro_pure_left ⟨rfl, hlimF, hcbVal⟩) trivial rfl ?_
    intro rv m' os' hsPost _
    obtain ⟨_, hsRW⟩ := hsPost.elim_pure_left
    exact ⟨hsRW, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsRW, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  have hfld : readField? linked.tags m' (.ptr b off) "nghttp2_session_callbacks" fld = some cbV :=
    readField_of_pointsToRW hfl hlo (hsRW.conseq (psep_emp_right _).mpr)
  exact ⟨fun h => absurd h hneVer, rfl, hfld, hfr, globalsKept_of_framePreserved_writes kept hdisj hfr⟩

/-! ## 3. Full `Goal.safety` Dispatch (`callbacks_calls`) for All 31 Public APIs -/

theorem callbacks_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Nghttp2.Lib.Callbacks.callbacksTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  have hlink := init_linked hi
  simp only [callbacksTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. nghttp2_session_callbacks_new
    dsimp only [nghttp2_session_callbacks_new_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨pVal, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcs, hs, ht, hp⟩ := alloc_out_call_ok hi (fnName := "nghttp2_session_callbacks_new")
      (tag := "nghttp2_session_callbacks") (pName := "callbacks_ptr") (sz := 232) kept os
      (by rw [hlink.1]; rfl) (by rw [hlink.1]; rfl) rfl
      (by rw [hlink.1]; exact cbs_size) (by rw [hlink.1]; exact cbs_size_typedef)
      (by decide) (by decide) (by decide) (by decide) hpre
    exact ⟨s, hcs, hs, ht, fun rv m' os' hst =>
      let ⟨h1, h2, h3, h4⟩ := hp rv m' os' hst
      ⟨(fun h => absurd h (by decide)), h1, h2, h3, h4⟩⟩
  · -- 2. nghttp2_session_callbacks_del
    dsimp only [nghttp2_session_callbacks_del_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨pVal, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcs, hs, ht, hp⟩ := free_del_call_ok hi (fnName := "nghttp2_session_callbacks_del")
      (tag := "nghttp2_session_callbacks") (pName := "callbacks") kept os
      (by rw [hlink.1]; rfl) (by rw [hlink.1]; rfl) rfl (by decide) hpre
    exact ⟨s, hcs, hs, ht, fun rv m' os' hst =>
      let ⟨h1, h2, h3, h4⟩ := hp rv m' os' hst
      ⟨(fun h => absurd h (by decide)), h1, h2, h3, h4⟩⟩
  · dsimp only [nghttp2_session_callbacks_set_send_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 0) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_send_callback2_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 8) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_recv_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 16) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_recv_callback2_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 24) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_frame_recv_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 32) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_invalid_frame_recv_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 40) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_data_chunk_recv_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 48) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_before_frame_send_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 56) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_frame_send_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 64) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_frame_not_send_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 72) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_stream_close_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 80) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_begin_headers_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 88) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_header_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 96) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_header_callback2_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 104) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_invalid_header_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 112) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_invalid_header_callback2_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 120) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_select_padding_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 128) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_select_padding_callback2_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 136) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_data_source_read_length_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 144) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_data_source_read_length_callback2_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 152) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_begin_frame_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 160) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_send_data_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 168) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_pack_extension_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 176) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_pack_extension_callback2_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 184) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_unpack_extension_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 192) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_on_extension_chunk_recv_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 200) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_error_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 208) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_error_callback2_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 216) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))
  · dsimp only [nghttp2_session_callbacks_set_rand_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨cbsV, _ | ⟨cbV, _ | _⟩⟩ <;> try cases hlen
    exact cb_setter_call_ok hi (foff := 224) kept os rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl hpre (hty _ _ (List.Mem.tail _ (List.Mem.head _)))

end Nghttp2.Proof.Callbacks
