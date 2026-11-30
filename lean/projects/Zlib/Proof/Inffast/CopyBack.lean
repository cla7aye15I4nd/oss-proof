import Zlib.Code.«inffast.c»
import Zlib.Proof.Core.LocalLift

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inffast

abbrev zU8Ty : CTy := .typedef "Z_U8" (.int .u64)
abbrev u8PtrTy : CTy := .ptr (.int .u8)

theorem sizeofTy_zU8 (tags : TypeEnv) : max 1 (sizeofTy tags zU8Ty) = 8 := by
  rw [← sizeofTy_unqual]; change max 1 (sizeofTy tags (.int .u64)) = 8; rw [sizeofTy_int]; decide

theorem alignofTy_zU8 (tags : TypeEnv) : max 1 (alignofTy tags zU8Ty) = 8 := by
  rw [← alignofTy_unqual]; change max 1 (alignofTy tags (.int .u64)) = 8; rw [alignofTy_int]; decide

theorem sizeofTy_u8Ptr (tags : TypeEnv) : max 1 (sizeofTy tags u8PtrTy) = 8 := by
  rw [← sizeofTy_unqual]; change max 1 (sizeofTy tags (.ptr (.int .u8))) = 8; rw [sizeofTy_ptr]; decide

theorem alignofTy_u8Ptr (tags : TypeEnv) : max 1 (alignofTy tags u8PtrTy) = 8 := by
  rw [← alignofTy_unqual]; change max 1 (alignofTy tags (.ptr (.int .u8))) = 8; rw [alignofTy_ptr]; decide

theorem sizeofTy_zU8_lt (tags : TypeEnv) : max 1 (sizeofTy tags zU8Ty) < ptrDiffLimit := by
  rw [sizeofTy_zU8]; decide

theorem alignofTy_zU8_pos (tags : TypeEnv) : 0 < max 1 (alignofTy tags zU8Ty) := by
  rw [alignofTy_zU8]; decide

theorem sizeofTy_u8Ptr_lt (tags : TypeEnv) : max 1 (sizeofTy tags u8PtrTy) < ptrDiffLimit := by
  rw [sizeofTy_u8Ptr]; decide

theorem alignofTy_u8Ptr_pos (tags : TypeEnv) : 0 < max 1 (alignofTy tags u8PtrTy) := by
  rw [alignofTy_u8Ptr]; decide

/-! ## Shared `inffast.c` Program & Libc Setup -/

theorem zlibExt_memcpy_iff (userExt : ExtHandler) :
    ∀ args m os out, zlibExt userExt "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out := by
  intro args m os out
  dsimp [zlibExt]
  have h1 : ("memcpy" == "LSEEK") = false := rfl
  have h2 : isStdLibcSym "memcpy" = true := by decide
  simp [h2]

noncomputable def inffastBaseSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt))
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))

theorem globalEnv_lookup_memcpy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    prog.globalEnv.lookup "memcpy" = none := by
  rw [h.globalEnv_eq]
  exact h.base.gEnv_lookup_none "memcpy" (by decide)

theorem enumConst_memcpy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Sem.enumConst? prog.tags "memcpy" = none := by
  rw [h.prog_tags_eq]
  exact enumConst_none_of_not_mem (by decide)

/-! ## 1. `load64` -/

def Load64Pre (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ (b : BlockId) (off : Int64), args = [.ptr b off] ∧ 0 ≤ off.toInt ∧
    ROByteBuf m b off.toInt.toNat (off.toInt.toNat + 8)

def Load64Post (m : Mem) (os : OSState) (_ : List Val) (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  (∃ bv : BitVec IntKind.u64.bits, rv = .int .u64 bv) ∧ MemUnchanged m m' ∧ os' = os

def load64Ann : AnnStmt :=
  AnnStmt.block
    (.stackDecl { name := "v", ty := zU8Ty, init? := some (.expr (.lit 1)) } ::
     AnnStmt.ofCStmtList (match inffastTU_fn_load64.body with | .block (_ :: tl) => tl | _ => []))

theorem load64Ann_erase : load64Ann.erase = inffastTU_fn_load64.body := rfl

theorem load64_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inffastBaseSpecs h userExt) inffastTU_fn_load64 load64Ann
      Load64Pre Load64Post := by
  rw [vcFn_nonVoid (ty := zU8Ty) rfl rfl rfl]
  intro m os _ _ _ ⟨b, off, hargs, h0_off, hro⟩
  subst hargs
  rcases hro with ⟨blkP, hbP, hloP, hhiP, hbytesP⟩
  have hroP : ROByteBuf m b off.toInt.toNat (off.toInt.toNat + 8) :=
    ⟨blkP, hbP, hloP, hhiP, hbytesP⟩
  have hlt_b : b < m.nextBlock := hroP.lt_nextBlock
  dsimp only [inffastTU_fn_load64, load64Ann, AnnStmt.ofCStmt, AnnStmt.ofCStmtList,
    AnnStmt.ofCStmtWithStack, AnnStmt.ofCStmtListWithStack]
  rw [h.prog_fnStatics_load64]
  vc_unfold
  -- 1. `Z_U8 v = 1;`
  have hsz_u8 : max 1 (sizeofTy prog.tags zU8Ty) < ptrDiffLimit := sizeofTy_zU8_lt prog.tags
  have hal_u8 : 0 < max 1 (alignofTy prog.tags zU8Ty) := alignofTy_zU8_pos prog.tags
  refine ⟨hsz_u8, hal_u8, ⟨_, rfl⟩, fun vBid hvle base hba => ?_⟩
  obtain ⟨m2, hwr2, hm2_next, hm2_other, hslot2, _, hrd2_u8⟩ :=
    writeVal_allocAt_u64 (tags := prog.tags) hvle (ty := zU8Ty) rfl hba 1
  have hwr2' : Sem.writeVal
      (allocAt m vBid hvle (max 1 (sizeofTy prog.tags zU8Ty)) (max 1 (alignofTy prog.tags zU8Ty))
        .rw .stack base (fun _ => .undef) hsz_u8 hal_u8 hba)
      vBid 0 (CTy.typedef "Z_U8" (.int .u64))
      (.int .u64 (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt)) = some m2 := hwr2
  rw [hwr2']
  have hne_vb : vBid ≠ b := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt_b hvle)
  have hnone_v : m.blocks vBid = none := m.fresh vBid hvle
  -- 2. `if (*(unsigned char *)&v)`
  vc_unfold
  rcases hslot2 with ⟨blkV2, hbV2, hszV2, halV2, hpermV2, hkindV2, hbaV2⟩
  have hslot2' : StackU64Slot m2 vBid := ⟨blkV2, hbV2, hszV2, halV2, hpermV2, hkindV2, hbaV2⟩
  refine ⟨⟨blkV2, hbV2⟩, ?_⟩
  rw [hrd2_u8]
  dsimp only
  rw [vcBranch_int]
  refine ⟨fun _ => ?_, fun h0_bad => False.elim (by revert h0_bad; decide)⟩
  -- 3. True branch: `zmemcpy(&v, p, 8); return v;`
  vc_unfold
  rw [globalEnv_lookup_memcpy h, enumConst_memcpy h, h.prog_fnProtos_memcpy]
  vc_unfold
  simp only [inffastBaseSpecs, SpecEnv.insert_apply]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [memcpySpec, CallSpec.of_ext]
  rw [coerceCallArgs_memcpy]
  dsimp only
  have hro2 : ROByteBuf m2 b off.toInt.toNat (off.toInt.toNat + 8) :=
    hroP.blocks_eq (hm2_other b hne_vb.symm)
  obtain ⟨bs, hbs_rd, hbs_len, hbs_concr⟩ :=
    hro2.readBytes (off := off) (Int.toNat_of_nonneg h0_off).symm (Nat.le_refl _) (Nat.le_refl _)
  have hdis : Libc.ptrDisjointOrEq vBid 0 b off 8 = true := by
    simp [Libc.ptrDisjointOrEq, hne_vb]
  refine ⟨⟨vBid, b, 0, off, 8, bs, (by simp only [IntKind.signed, ↓reduceIte]; rfl), hdis,
    (by simpa using hbs_rd), (by simpa using hslot2'.validWritableRange_8)⟩, ?_⟩
  intro rv m' os' ⟨bd, bs', od, os_, n, hargs', _, hos', hm'_next, hm'_other, hm'_wr⟩
  cases hargs'
  subst hos'
  obtain ⟨blkV', hbV', hwa⟩ := hm'_wr blkV2 bs hbV2 hbs_rd
  have hslot' : StackU64Slot m' vBid :=
    ⟨blkV', hbV', hwa.1.1.symm ▸ hszV2, hwa.1.2.1.symm ▸ halV2,
     hwa.1.2.2.1.symm ▸ hpermV2, hwa.1.2.2.2.1.symm ▸ hkindV2, hwa.1.2.2.2.2.symm ▸ hbaV2⟩
  have hconcr' : ∀ i < 8, ∃ blk, m'.blocks vBid = some blk ∧ ∃ u : UInt8, blk.bytes i = .byte u := by
    intro i hi
    have hnat : (0 : Int64).toInt.toNat = 0 := by decide
    have hbi := hwa.2 i
    rw [hnat, hbs_len] at hbi
    have hcond : 0 ≤ i ∧ i < 0 + 8 := ⟨Nat.zero_le i, hi⟩
    simp only [hcond, and_self, ↓reduceIte, Nat.sub_zero] at hbi
    have hmem : bs[i] ∈ bs := List.getElem_mem (by omega)
    obtain ⟨u, hu⟩ := hbs_concr bs[i] hmem
    refine ⟨blkV', hbV', u, ?_⟩
    rw [hbi, List.getElem?_eq_getElem (by omega), Option.getD_some, hu]
  obtain ⟨bv, hrd_v⟩ := hslot'.readVal_u64_of_concrete (tags := prog.tags) (ty := zU8Ty) rfl hconcr'
  vc_unfold
  refine ⟨⟨blkV', hbV'⟩, ?_⟩
  rw [hrd_v]
  dsimp only
  have hm_unch : MemUnchanged m (m'.freeStack [vBid]) := by
    refine MemUnchanged.freeStack_fresh hnone_v
      (Nat.le_trans hvle (Nat.le_trans (Nat.le_succ vBid)
        (by change vBid + 1 ≤ m'.nextBlock; rw [← hm2_next]; exact hm'_next))) ?_
      ⟨blkV', hbV', hwa.1.2.2.2.1.symm ▸ hkindV2⟩
    intro x hne_x
    rw [hm'_other x hne_x, hm2_other x hne_x]
  dsimp only [Load64Post, Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte]
  exact ⟨⟨BitVec.ofInt 64 bv.toNat, rfl⟩, hm_unch, rfl⟩

noncomputable def load64Spec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    CallSpec prog zlibPointerConfig (zlibExt userExt) :=
  CallSpec.of_vcFn (inffastBaseSpecs h userExt) inffastTU_fn_load64 load64Ann
    Load64Pre Load64Post h.prog_fns_load64 load64Ann_erase
    (fun p hp => by simp [inffastTU_fn_load64] at hp; subst hp; rfl)
    (Or.inl rfl)
    (fun _ _ _ _ m1 m2 _ hle heq ⟨hrv, ⟨hn, hb⟩, hos⟩ =>
      ⟨hrv, ⟨Nat.le_trans hn hle, fun b => (heq b).trans (hb b)⟩, hos⟩)
    (fun bs _ habs hagree _ _ ⟨b, off, hargs, h0, hro⟩ =>
      ⟨b, off, hargs, h0, hro.of_regSlotExt habs hagree⟩)
    (fun ⟨_, ⟨hn, hb⟩, _⟩ => ⟨hn, fun b blk hbm _ => (hb b).trans hbm⟩)
    (fun bs hnb habs hagree _ _ _ ⟨hrv, ⟨hn, hb⟩, hos⟩ =>
      ⟨hrv, ⟨by rw [dropBlks_nextBlock]; exact Nat.le_trans hnb hn, fun x => by
        by_cases hmem : x ∈ bs
        · rw [dropBlks_blocks_mem _ _ hmem, habs x hmem]
        · rw [dropBlks_blocks_not_mem _ _ hmem, hb x, hagree x hmem]⟩, hos⟩)
    (load64_vcFn h userExt)

/-! ## 2. `copy_back` -/

def CopyBackPre (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ (b : BlockId) (outOff : Int64) (dist len : BitVec IntKind.u32.bits) (beg cap : Nat),
    args = [.ptr b outOff, .int .u32 dist, .int .u32 len] ∧
    0 ≤ outOff.toInt ∧
    1 ≤ dist.toNat ∧
    1 ≤ len.toNat ∧
    beg + dist.toNat ≤ outOff.toInt.toNat ∧
    outOff.toInt.toNat + len.toNat + 15 ≤ cap ∧
    CursorBuf m b beg outOff.toInt.toNat cap

def CopyBackPost (m : Mem) (os : OSState) (args : List Val) (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ (b : BlockId) (outOff : Int64) (dist len : BitVec IntKind.u32.bits),
    args = [.ptr b outOff, .int .u32 dist, .int .u32 len] ∧
    rv = .ptr b (Int64.ofInt (outOff.toInt + len.toNat)) ∧
    os' = os ∧
    ∀ beg cap,
      0 ≤ outOff.toInt → 1 ≤ dist.toNat → 1 ≤ len.toNat →
      beg + dist.toNat ≤ outOff.toInt.toNat →
      outOff.toInt.toNat + len.toNat + 15 ≤ cap →
      CursorBuf m b beg outOff.toInt.toNat cap →
      CursorBuf m' b beg (outOff.toInt.toNat + len.toNat) cap ∧
      MemMutRange m m' b outOff.toInt.toNat cap

def CopyLoopInv (trackFrom : Bool := true) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (b : BlockId) (outOff0 outOff fromOff stopOff : Int64) (dist len : BitVec IntKind.u32.bits) (curPos : Nat),
    s0.regs = [ ("stop", .ptr b stopOff, u8PtrTy),
                ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                ("len", .int .u32 len, .int .u32),
                ("dist", .int .u32 dist, .int .u32),
                ("out", .ptr b outOff0, u8PtrTy) ] ∧
    s.regs = [ ("stop", .ptr b stopOff, u8PtrTy),
               ("from", .ptr b fromOff, u8PtrTy),
               ("len", .int .u32 len, .int .u32),
               ("dist", .int .u32 dist, .int .u32),
               ("out", .ptr b outOff, u8PtrTy) ] ∧
    s.stack = s0.stack ∧
    s.os = s0.os ∧
    0 ≤ outOff0.toInt ∧
    1 ≤ dist.toNat ∧
    1 ≤ len.toNat ∧
    stopOff.toInt = outOff0.toInt + len.toNat ∧
    outOff0.toInt.toNat ≤ curPos ∧
    curPos < outOff0.toInt.toNat + len.toNat ∧
    n = (outOff0.toInt.toNat + len.toNat) - curPos ∧
    outOff.toInt = (curPos : Int) ∧
    (trackFrom = true → fromOff.toInt = (curPos : Int) - (dist.toNat : Int)) ∧
    ∀ beg cap,
      beg + dist.toNat ≤ outOff0.toInt.toNat →
      outOff0.toInt.toNat + len.toNat + 15 ≤ cap →
      CursorBuf s0.mem b beg outOff0.toInt.toNat cap →
      CursorBuf s.mem b beg curPos cap ∧
      MemMutRange s0.mem s.mem b outOff0.toInt.toNat cap

def copyLoopMeas (s : SymState) : Nat :=
  match s.regs.lookup "stop", s.regs.lookup "out" with
  | some (.ptr _ stopOff, _), some (.ptr _ outOff, _) => stopOff.toInt.toNat - outOff.toInt.toNat
  | _, _ => 0

def copyBackAnn : AnnStmt :=
  let condLt : CExpr := .binary .lt (.var "out") (.var "stop")
  let directLoop (step : Int) : AnnStmt :=
    .doWhileLoop
      (.block
        [ .expr ((CExpr.var "memcpy").call [.var "out", .var "from", .lit step]),
          .expr (.assign .addEq (.var "out") (.lit step)),
          .expr (.assign .addEq (.var "from") (.lit step)) ])
      condLt (CopyLoopInv true) copyLoopMeas
  .block
    [ .decl { name := "from", ty := u8PtrTy,
              init? := some (.expr (.binary .sub (.var "out") (.var "dist"))) },
      .decl { name := "stop", ty := u8PtrTy,
              init? := some (.expr (.binary .add (.var "out") (.var "len"))) },
      .ifStmt (.binary .ge (.var "dist") (.lit 16))
        (.block [directLoop 16, .returnStmt (some (.var "stop"))]) none,
      .ifStmt (.binary .ge (.var "dist") (.lit 8))
        (.block [directLoop 8, .returnStmt (some (.var "stop"))]) none,
      .ifStmt (.binary .eq (.var "dist") (.lit 1))
        (.block
          [ .stackDecl { name := "run", ty := zU8Ty,
                         init? := some (.expr (.deref (.var "from"))) },
            .expr (.assign .orEq (.var "run") (.binary .shl (.var "run") (.lit 8))),
            .expr (.assign .orEq (.var "run") (.binary .shl (.var "run") (.lit 16))),
            .expr (.assign .orEq (.var "run") (.binary .shl (.var "run") (.lit 32))),
            .doWhileLoop
              (.block
                [ .expr ((CExpr.var "memcpy").call [.var "out", .addrOf (.var "run"), .lit 8]),
                  .expr (.assign .addEq (.var "out") (.lit 8)) ])
              condLt (CopyLoopInv false) copyLoopMeas,
            .returnStmt (some (.var "stop")) ]) none,
      .doWhileLoop
        (.block
          [ .stackDecl { name := "v", ty := zU8Ty, init? := none },
            .expr ((CExpr.var "memcpy").call [.addrOf (.var "v"), .var "from", .lit 8]),
            .expr ((CExpr.var "memcpy").call [.var "out", .addrOf (.var "v"), .lit 8]),
            .expr (.assign .addEq (.var "out") (.var "dist")),
            .expr (.assign .addEq (.var "from") (.var "dist")) ])
        condLt (CopyLoopInv true) copyLoopMeas,
      .returnStmt (some (.var "stop")) ]

theorem copyBackAnn_erase : copyBackAnn.erase = inffastTU_fn_copy_back.body := rfl

theorem copyLoopInv_init (trackFrom : Bool) {b : BlockId} {outOff stopOff : Int64}
    {dist len : BitVec IntKind.u32.bits} {stk : Env} {m : Mem} {os : OSState}
    (h0 : 0 ≤ outOff.toInt) (hd : 1 ≤ dist.toNat) (hl : 1 ≤ len.toNat)
    (hstop : stopOff.toInt = outOff.toInt + len.toNat) (hlo_sub : 0 ≤ outOff.toInt - dist.toNat)
    (hhi_sub : outOff.toInt - dist.toNat < 2 ^ 63) :
    let s0 : SymState :=
      { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                  ("from", .ptr b (Int64.ofInt (outOff.toInt - dist.toNat)), u8PtrTy),
                  ("len", .int .u32 len, .int .u32),
                  ("dist", .int .u32 dist, .int .u32),
                  ("out", .ptr b outOff, u8PtrTy) ]
        stack := stk, mem := m, os := os }
    CopyLoopInv trackFrom s0 (copyLoopMeas s0) s0 := by
  intro s0
  refine ⟨b, outOff, outOff, Int64.ofInt (outOff.toInt - dist.toNat), stopOff, dist, len,
    outOff.toInt.toNat, rfl, rfl, rfl, rfl, h0, hd, hl, hstop, Nat.le_refl _, by omega, ?_,
    by omega, fun _ => by have hsub := int64_ofInt_toInt (by omega) hhi_sub; omega, ?_⟩
  · simp [copyLoopMeas, s0, RegEnv.lookup, show stopOff.toInt.toNat = outOff.toInt.toNat + len.toNat by omega]
  · intro beg cap _ _ hcb
    exact ⟨hcb, MemMutRange.refl m b outOff.toInt.toNat cap⟩

theorem copyLoop_after_step (trackFrom : Bool)
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {b : BlockId} {outOff0 stopOff outOff' fromOff' : Int64}
    {dist len : BitVec IntKind.u32.bits} {curPos' : Nat} {s0 s' : SymState} {n : Nat}
    {kNormal : SymState → Prop}
    (hregs : s'.regs = [ ("stop", .ptr b stopOff, u8PtrTy),
                         ("from", .ptr b fromOff', u8PtrTy),
                         ("len", .int .u32 len, .int .u32),
                         ("dist", .int .u32 dist, .int .u32),
                         ("out", .ptr b outOff', u8PtrTy) ])
    (hstk : s'.stack = s0.stack) (hos : s'.os = s0.os)
    (hs0_regs : s0.regs = [ ("stop", .ptr b stopOff, u8PtrTy),
                            ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                            ("len", .int .u32 len, .int .u32),
                            ("dist", .int .u32 dist, .int .u32),
                            ("out", .ptr b outOff0, u8PtrTy) ])
    (h0 : 0 ≤ outOff0.toInt) (hd : 1 ≤ dist.toNat) (hl : 1 ≤ len.toNat)
    (hstop : stopOff.toInt = outOff0.toInt + len.toNat)
    (hle0 : outOff0.toInt.toNat ≤ curPos')
    (hlt_n : outOff0.toInt.toNat + len.toNat - curPos' < n)
    (hcap_le : curPos' ≤ outOff0.toInt.toNat + len.toNat + 15)
    (hout' : outOff'.toInt = (curPos' : Int))
    (hfrom' : trackFrom = true → fromOff'.toInt = (curPos' : Int) - dist.toNat)
    (hcb_pres : ∀ beg cap,
      beg + dist.toNat ≤ outOff0.toInt.toNat →
      outOff0.toInt.toNat + len.toNat + 15 ≤ cap →
      CursorBuf s0.mem b beg outOff0.toInt.toNat cap →
      CursorBuf s'.mem b beg curPos' cap ∧
      MemMutRange s0.mem s'.mem b outOff0.toInt.toNat cap)
    (hcb_base : ∃ beg cap,
      beg + dist.toNat ≤ outOff0.toInt.toNat ∧
      outOff0.toInt.toNat + len.toNat + 15 ≤ cap ∧
      CursorBuf s'.mem b beg curPos' cap)
    (hexit :
      (∀ beg cap,
        beg + dist.toNat ≤ outOff0.toInt.toNat →
        outOff0.toInt.toNat + len.toNat + 15 ≤ cap →
        CursorBuf s0.mem b beg outOff0.toInt.toNat cap →
        CursorBuf s'.mem b beg (outOff0.toInt.toNat + len.toNat) cap ∧
        MemMutRange s0.mem s'.mem b outOff0.toInt.toNat cap) →
      kNormal s') :
    vcVarCont prog baseEnv s'.regs s'.stack s'.mem s'.os [] [] "out"
      (fun v1 t1 s1 mv1 mh1 =>
        vcExprR prog cfg contracts baseEnv s1 mv1 mh1 (.var "stop") fun v2 t2 s2 _mv2 _mh2 =>
          vcBinary cfg prog.tags s2.mem .lt v1 t1 v2 t2 fun rv _ =>
            vcBranch rv (copyLoopMeas s2 < n ∧ CopyLoopInv trackFrom s0 (copyLoopMeas s2) s2) (kNormal s2))
      (s'.regs.lookup "out") := by
  rcases s' with ⟨regs', stk', mem', os'⟩
  dsimp only at hregs hstk hos hcb_pres hcb_base
  subst hregs hstk hos
  vc_unfold; vc_unfold; vc_unfold
  rw [vcBinary_ptr_ptr_lt]
  obtain ⟨beg0, cap0, hbeg0, hcap0, hcb0⟩ := hcb_base
  have hstop_pos : stopOff.toInt = ((outOff0.toInt.toNat + len.toNat : Nat) : Int) := by omega
  have hcmp := hcb0.evalPtrCmp_lt hout' hstop_pos (by omega) (by omega)
  simp only [Sem.applyBinary, u8PtrTy, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte]
  rw [hcmp]
  dsimp only [Option.map]
  rw [vcBranch_int]
  by_cases hlt : curPos' < outOff0.toInt.toNat + len.toNat
  · simp only [hlt, decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun h0_bad => False.elim (by revert h0_bad; decide)⟩
    have hmeas : copyLoopMeas ⟨[ ("stop", .ptr b stopOff, u8PtrTy),
                                  ("from", .ptr b fromOff', u8PtrTy),
                                  ("len", .int .u32 len, .int .u32),
                                  ("dist", .int .u32 dist, .int .u32),
                                  ("out", .ptr b outOff', u8PtrTy) ],
                                s0.stack, mem', s0.os⟩ =
        outOff0.toInt.toNat + len.toNat - curPos' := by
      simp [copyLoopMeas, RegEnv.lookup,
        show stopOff.toInt.toNat = outOff0.toInt.toNat + len.toNat by omega,
        show outOff'.toInt.toNat = curPos' by omega]
    rw [hmeas]
    exact ⟨hlt_n, b, outOff0, outOff', fromOff', stopOff, dist, len, curPos',
      hs0_regs, rfl, rfl, rfl, h0, hd, hl, hstop, hle0, hlt, rfl, hout', hfrom', hcb_pres⟩
  · have hge : outOff0.toInt.toNat + len.toNat ≤ curPos' := Nat.le_of_not_lt hlt
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h1_bad => False.elim (by revert h1_bad; decide), fun _ => hexit fun beg cap hbeg hcap hcb => ?_⟩
    obtain ⟨hcb', hmut'⟩ := hcb_pres beg cap hbeg hcap hcb
    exact ⟨hcb'.shrink_cur (by omega) hge, hmut'⟩

theorem copy_back_direct_loop_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {b : BlockId} {outOff0 stopOff : Int64} {dist len : BitVec IntKind.u32.bits}
    {m : Mem} {os : OSState} {k : ContPost}
    (step : Nat) (hstep_le : step ≤ dist.toNat) (hstep_pos : 1 ≤ step) (hstep_16 : step ≤ 16)
    (h0 : 0 ≤ outOff0.toInt) (hd : 1 ≤ dist.toNat) (hl : 1 ≤ len.toNat)
    (hstop : stopOff.toInt = outOff0.toInt + len.toNat)
    (hpre_cb : ∃ beg cap, beg + dist.toNat ≤ outOff0.toInt.toNat ∧
      outOff0.toInt.toNat + len.toNat + 15 ≤ cap ∧
      CursorBuf m b beg outOff0.toInt.toNat cap)
    (hexit : ∀ s',
      s'.regs.lookup "stop" = some (.ptr b stopOff, u8PtrTy) →
      s'.stack = [] → s'.os = os →
      (∀ beg cap,
        beg + dist.toNat ≤ outOff0.toInt.toNat →
        outOff0.toInt.toNat + len.toNat + 15 ≤ cap →
        CursorBuf m b beg outOff0.toInt.toNat cap →
        CursorBuf s'.mem b beg (outOff0.toInt.toNat + len.toNat) cap ∧
        MemMutRange m s'.mem b outOff0.toInt.toNat cap) →
      k.normal s') :
    let s0 : SymState :=
      { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                  ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                  ("len", .int .u32 len, .int .u32),
                  ("dist", .int .u32 dist, .int .u32),
                  ("out", .ptr b outOff0, u8PtrTy) ]
        stack := [], mem := m, os := os }
    vcStmt prog zlibPointerConfig (inffastBaseSpecs h userExt)
      prog.globalEnv u8PtrTy k s0
      (.doWhileLoop
        (.block
          [ .expr ((CExpr.var "memcpy").call [.var "out", .var "from", .lit (step : Int)]),
            .expr (.assign .addEq (.var "out") (.lit (step : Int))),
            .expr (.assign .addEq (.var "from") (.lit (step : Int))) ])
        (.binary .lt (.var "out") (.var "stop"))
        (CopyLoopInv true) copyLoopMeas) := by
  intro s0
  obtain ⟨beg0, cap0, hbeg0, hcap0, hcb0⟩ := hpre_cb
  have hlt63 : cap0 < 2 ^ 63 := by
    rcases hcb0 with ⟨blk0, _, _, _, _, hcs0, _⟩
    have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
  dsimp only [s0]
  vc_unfold
  refine ⟨copyLoopInv_init true h0 hd hl hstop (by omega) (by omega), ?_⟩
  intro n s1 ⟨b1, o0, outOff, fromOff, stopOff1, dist1, len1, curPos,
    hs0_eq, hs1_regs, hs1_stk, hs1_os, _, _, _, _, hle0, hlt_stop, hn, hout, hfrom_fn, hcb_pres⟩
  have hfrom := hfrom_fn rfl
  have heq_s0 : b1 = b ∧ o0 = outOff0 ∧ stopOff1 = stopOff ∧ dist1 = dist ∧ len1 = len := by
    simp only [List.cons.injEq, Prod.mk.injEq] at hs0_eq
    rcases hs0_eq with ⟨⟨_, hso, _⟩, _, ⟨_, hlen, _⟩, ⟨_, hdist, _⟩, ⟨_, hoo, _⟩, _⟩
    exact ⟨by cases hoo; rfl, by cases hoo; rfl, by cases hso; rfl, by cases hdist; rfl, by cases hlen; rfl⟩
  obtain ⟨hb_eq, ho_eq, hst_eq, hd_eq, hl_eq⟩ := heq_s0
  subst b1 o0 stopOff1 dist1 len1
  obtain ⟨hcb1, _⟩ := hcb_pres beg0 cap0 hbeg0 hcap0 hcb0
  rcases s1 with ⟨regs1, stk1, mem1, os1⟩
  dsimp only at hs1_regs hs1_stk hs1_os hcb1
  subst hs1_regs hs1_stk hs1_os
  vc_unfold; vc_unfold
  rw [globalEnv_lookup_memcpy h, enumConst_memcpy h, h.prog_fnProtos_memcpy]
  vc_unfold; vc_unfold
  simp only [inffastBaseSpecs, SpecEnv.insert_apply]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [memcpySpec, CallSpec.of_ext]
  rw [coerceCallArgs_memcpy]
  dsimp only
  have hbv_i32 : (BitVec.ofInt IntKind.i32.bits (step : Int)).toInt = step := by
    change (BitVec.ofInt 32 (step : Int)).toInt = step
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbv_step : (BitVec.ofInt 64 (step : Int)).toNat = step := by
    rw [BitVec.toNat_ofInt]
    have : (step : Int) % 2 ^ 64 = step := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  have hn2_bv : BitVec.ofInt IntKind.u64.bits
      (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits (step : Int)).toInt
       else ↑(BitVec.ofInt IntKind.i32.bits (step : Int)).toNat) =
      BitVec.ofInt 64 (step : Int) := by
    simp only [IntKind.signed, ↓reduceIte, hbv_i32]
    rfl
  have hn2_eq : (BitVec.ofInt IntKind.u64.bits
      (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits (step : Int)).toInt
       else ↑(BitVec.ofInt IntKind.i32.bits (step : Int)).toNat)).toNat = step := by
    rw [hn2_bv]; exact hbv_step
  have hdis : Libc.ptrDisjointOrEq b outOff b fromOff (BitVec.ofInt 64 step).toNat = true := by
    rw [hbv_step]
    simp only [Libc.ptrDisjointOrEq, bne_self_eq_false, Bool.false_or, hfrom, hout,
      Bool.or_eq_true, decide_eq_true_eq]
    right; omega
  have hfrom_pos : fromOff.toInt = ((curPos - dist.toNat : Nat) : Int) := by omega
  obtain ⟨bs, hbs_rd, hbs_len, hbs_concr⟩ :=
    hcb1.readBytes_partial (n := step) hfrom_pos (by omega)
  have hconcr_all : ∀ j < step, ∃ u : UInt8, bs[j]? = some (.byte u) := fun j hj =>
    hbs_concr j hj (by omega) (by omega)
  have hwr1 : Libc.validWritableRange mem1 b outOff step = true :=
    hcb1.validWritableRange hout (by omega)
  refine ⟨⟨b, b, outOff, fromOff, BitVec.ofInt 64 step, bs,
    congrArg (fun x => [Val.ptr b outOff, Val.ptr b fromOff, Val.int .u64 x]) hn2_bv,
    hdis, (by rw [hbv_step]; exact hbs_rd), (by rw [hbv_step]; exact hwr1)⟩, ?_⟩
  intro rv m2 os2 ⟨bd, bsrc, od, os_, n2, hargs2, _, hos2, hm2_next, hm2_other, hm2_wr⟩
  cases hargs2
  subst hos2
  have hpres_2 : ∀ beg cap,
      beg + dist.toNat ≤ outOff0.toInt.toNat →
      outOff0.toInt.toNat + len.toNat + 15 ≤ cap →
      CursorBuf m b beg outOff0.toInt.toNat cap →
      CursorBuf m2 b beg (curPos + step) cap ∧
      MemMutRange m m2 b outOff0.toInt.toNat cap := by
    intro beg cap hbeg hcap hcb
    obtain ⟨hcb_s1, hmut_s1⟩ := hcb_pres beg cap hbeg hcap hcb
    rcases hcb_s1 with ⟨blk1, hb1, hp1, h1, h2, h3, h4⟩
    obtain ⟨blk2, hb2, hwa⟩ := hm2_wr blk1 bs hb1 (by
      have h := hn2_eq; dsimp only [IntKind.u64, IntKind.bits] at h ⊢; rw [h]; exact hbs_rd)
    refine ⟨CursorBuf.write_advance ⟨blk1, hb1, hp1, h1, h2, h3, h4⟩ hb1 hb2 hwa hout
      (by omega) (by omega) (fun j hj => hconcr_all j (by omega)), ?_⟩
    refine MemMutRange.trans hmut_s1
      (MemMutRange.of_blockWrittenAt (bs := bs) hm2_next hm2_other hout hle0 (by rw [hbs_len]; omega) ?_)
    intro blk hb_eq
    rw [hb1] at hb_eq; cases hb_eq
    exact ⟨blk2, hb2, hwa⟩
  obtain ⟨hcb2, _⟩ := hpres_2 beg0 cap0 hbeg0 hcap0 hcb0
  -- Step `out += step;` and `from += step;`
  vc_unfold; vc_unfold
  have hadd_out := hcb2.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags)
    (off := outOff) (el := .int .u8) hout (k := step) (by omega) rfl
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, u8PtrTy, CTy.isPtr, CTy.unqual,
    Bool.true_or, ↓reduceIte, hbv_i32]
  rw [hadd_out]
  dsimp only [Option.map]
  vc_unfold
  refine ⟨Or.inr ⟨b, _, rfl⟩, fun outOff' houtOff' => ?_⟩
  subst outOff'
  vc_unfold; vc_unfold; vc_unfold
  have hout' : (Int64.ofInt (outOff.toInt + (step : Int))).toInt = ((curPos + step : Nat) : Int) := by
    rw [int64_ofInt_toInt (by omega) (by omega)]; omega
  have hadd_from := hcb2.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags)
    (off := fromOff) (el := .int .u8) hfrom_pos (k := step) (by omega) rfl
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, CTy.isPtr, CTy.unqual,
    Bool.true_or, ↓reduceIte, hbv_i32]
  rw [hadd_from]
  dsimp only [Option.map]
  vc_unfold
  refine ⟨Or.inr ⟨b, _, rfl⟩, fun fromOff' hfromOff' => ?_⟩
  subst fromOff'
  have hfrom' : (Int64.ofInt (fromOff.toInt + (step : Int))).toInt = ((curPos + step : Nat) : Int) - dist.toNat := by
    rw [int64_ofInt_toInt (by omega) (by omega)]; omega
  exact copyLoop_after_step true
    (prog := prog) (cfg := zlibPointerConfig)
    (contracts := (inffastBaseSpecs h userExt).toContracts) (baseEnv := prog.globalEnv)
    (b := b) (curPos' := curPos + step)
    (outOff' := Int64.ofInt (outOff.toInt + (step : Int)))
    (fromOff' := Int64.ofInt (fromOff.toInt + (step : Int)))
    (s0 := s0) (s' := { regs := _, stack := [], mem := m2, os := os2 }) (n := n)
    (h0 := h0) (hd := hd) (hl := hl) (hstop := hstop)
    rfl rfl rfl rfl
    (by omega) (by omega) (by omega) hout' (fun _ => hfrom')
    hpres_2
    ⟨beg0, cap0, hbeg0, hcap0, hcb2⟩
    (fun hfin => hexit _ (by simp [RegEnv.lookup]) rfl rfl hfin)

theorem copy_back_direct_loop_vc_unfolded {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {b : BlockId} {outOff0 stopOff : Int64} {dist len : BitVec IntKind.u32.bits}
    {m : Mem} {os : OSState}
    {kNormal : SymState → Prop} {kReturn : Val → Mem → OSState → Prop}
    {kGoto : String → SymState → Prop}
    (step : Nat) (hstep_le : step ≤ dist.toNat) (hstep_pos : 1 ≤ step) (hstep_16 : step ≤ 16)
    (h0 : 0 ≤ outOff0.toInt) (hd : 1 ≤ dist.toNat) (hl : 1 ≤ len.toNat)
    (hstop : stopOff.toInt = outOff0.toInt + len.toNat)
    (hpre_cb : ∃ beg cap, beg + dist.toNat ≤ outOff0.toInt.toNat ∧
      outOff0.toInt.toNat + len.toNat + 15 ≤ cap ∧
      CursorBuf m b beg outOff0.toInt.toNat cap)
    (hexit : ∀ s',
      s'.regs.lookup "stop" = some (.ptr b stopOff, u8PtrTy) →
      s'.stack = [] → s'.os = os →
      (∀ beg cap,
        beg + dist.toNat ≤ outOff0.toInt.toNat →
        outOff0.toInt.toNat + len.toNat + 15 ≤ cap →
        CursorBuf m b beg outOff0.toInt.toNat cap →
        CursorBuf s'.mem b beg (outOff0.toInt.toNat + len.toNat) cap ∧
        MemMutRange m s'.mem b outOff0.toInt.toNat cap) →
      kNormal s') :
    CopyLoopInv true
        { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                    ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                    ("len", .int .u32 len, .int .u32),
                    ("dist", .int .u32 dist, .int .u32),
                    ("out", .ptr b outOff0, u8PtrTy) ]
          stack := [], mem := m, os := os }
        (copyLoopMeas
          { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                      ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                      ("len", .int .u32 len, .int .u32),
                      ("dist", .int .u32 dist, .int .u32),
                      ("out", .ptr b outOff0, u8PtrTy) ]
            stack := [], mem := m, os := os })
        { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                    ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                    ("len", .int .u32 len, .int .u32),
                    ("dist", .int .u32 dist, .int .u32),
                    ("out", .ptr b outOff0, u8PtrTy) ]
          stack := [], mem := m, os := os } ∧
    ∀ n s1,
      CopyLoopInv true
          { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                      ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                      ("len", .int .u32 len, .int .u32),
                      ("dist", .int .u32 dist, .int .u32),
                      ("out", .ptr b outOff0, u8PtrTy) ]
            stack := [], mem := m, os := os }
          n s1 →
      vcStmtGen true prog zlibPointerConfig (inffastBaseSpecs h userExt).toContracts
        prog.globalEnv u8PtrTy
        { normal := fun s2 =>
            vcExprR prog zlibPointerConfig (inffastBaseSpecs h userExt).toContracts
              prog.globalEnv s2 [] [] (.binary .lt (.var "out") (.var "stop"))
              fun vc _ s3 _ _ =>
                vcBranch vc
                  (copyLoopMeas s3 < n ∧
                    CopyLoopInv true
                      { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                                  ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                                  ("len", .int .u32 len, .int .u32),
                                  ("dist", .int .u32 dist, .int .u32),
                                  ("out", .ptr b outOff0, u8PtrTy) ]
                        stack := [], mem := m, os := os }
                      (copyLoopMeas s3) s3)
                  (kNormal s3),
          onBreak := kNormal,
          onContinue := fun s2 =>
            vcExprR prog zlibPointerConfig (inffastBaseSpecs h userExt).toContracts
              prog.globalEnv s2 [] [] (.binary .lt (.var "out") (.var "stop"))
              fun vc _ s3 _ _ =>
                vcBranch vc
                  (copyLoopMeas s3 < n ∧
                    CopyLoopInv true
                      { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                                  ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                                  ("len", .int .u32 len, .int .u32),
                                  ("dist", .int .u32 dist, .int .u32),
                                  ("out", .ptr b outOff0, u8PtrTy) ]
                        stack := [], mem := m, os := os }
                      (copyLoopMeas s3) s3)
                  (kNormal s3),
          onReturn := kReturn,
          onGoto := fun lbl s3 => kGoto lbl s3 }
        s1 (.block
          [ .expr ((CExpr.var "memcpy").call [.var "out", .var "from", .lit (step : Int)]),
            .expr (.assign .addEq (.var "out") (.lit (step : Int))),
            .expr (.assign .addEq (.var "from") (.lit (step : Int))) ]) := by
  let k : ContPost :=
    { normal := kNormal, onBreak := fun _ => False, onContinue := fun _ => False,
      onReturn := kReturn, onGoto := kGoto }
  have hv := copy_back_direct_loop_vc h userExt (k := k) step hstep_le hstep_pos hstep_16
    h0 hd hl hstop hpre_cb hexit
  have hno_lbl : ∀ lbl, AnnStmt.annHasLabel lbl
      (.block
        [ .expr ((CExpr.var "memcpy").call [.var "out", .var "from", .lit (step : Int)]),
          .expr (.assign .addEq (.var "out") (.lit (step : Int))),
          .expr (.assign .addEq (.var "from") (.lit (step : Int))) ]) = false := fun _ => rfl
  simpa only [k, vcStmt_eq_vcStmtGen, vcStmtGen_doWhileLoop_mk, contPost_normal_mk,
    contPost_onBreak_mk, contPost_onContinue_mk, contPost_onReturn_mk, contPost_onGoto_mk,
    ↓reduceIte, hno_lbl, beq_self_eq_true, true_and] using hv

theorem copy_back_short_loop_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {b : BlockId} {outOff0 stopOff : Int64} {dist len : BitVec IntKind.u32.bits}
    {m : Mem} {os : OSState} {k : ContPost}
    (hdist_lo : 2 ≤ dist.toNat) (hdist_hi : dist.toNat < 8)
    (h0 : 0 ≤ outOff0.toInt) (hd : 1 ≤ dist.toNat) (hl : 1 ≤ len.toNat)
    (hstop : stopOff.toInt = outOff0.toInt + len.toNat)
    (hpre_cb : ∃ beg cap, beg + dist.toNat ≤ outOff0.toInt.toNat ∧
      outOff0.toInt.toNat + len.toNat + 15 ≤ cap ∧
      CursorBuf m b beg outOff0.toInt.toNat cap)
    (hexit : ∀ s',
      s'.regs.lookup "stop" = some (.ptr b stopOff, u8PtrTy) →
      s'.stack = [] → s'.os = os →
      (∀ beg cap,
        beg + dist.toNat ≤ outOff0.toInt.toNat →
        outOff0.toInt.toNat + len.toNat + 15 ≤ cap →
        CursorBuf m b beg outOff0.toInt.toNat cap →
        CursorBuf s'.mem b beg (outOff0.toInt.toNat + len.toNat) cap ∧
        MemMutRange m s'.mem b outOff0.toInt.toNat cap) →
      k.normal s') :
    let s0 : SymState :=
      { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                  ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                  ("len", .int .u32 len, .int .u32),
                  ("dist", .int .u32 dist, .int .u32),
                  ("out", .ptr b outOff0, u8PtrTy) ]
        stack := [], mem := m, os := os }
    vcStmt prog zlibPointerConfig (inffastBaseSpecs h userExt)
      prog.globalEnv u8PtrTy k s0
      (.doWhileLoop
        (.block
          [ .stackDecl { name := "v", ty := zU8Ty },
            .expr ((CExpr.var "memcpy").call [(CExpr.var "v").addrOf, .var "from", .lit 8]),
            .expr ((CExpr.var "memcpy").call [.var "out", (CExpr.var "v").addrOf, .lit 8]),
            .expr (.assign .addEq (.var "out") (.var "dist")),
            .expr (.assign .addEq (.var "from") (.var "dist")) ])
        (.binary .lt (.var "out") (.var "stop"))
        (CopyLoopInv true) copyLoopMeas) := by
  intro s0
  obtain ⟨beg0, cap0, hbeg0, hcap0, hcb0⟩ := hpre_cb
  have hlt63 : cap0 < 2 ^ 63 := by
    rcases hcb0 with ⟨blk0, _, _, _, _, hcs0, _⟩
    have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hcontracts_memcpy : (inffastBaseSpecs h userExt).toContracts "memcpy" =
      some (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).toCallContract := by
    simp [inffastBaseSpecs, SpecEnv.toContracts_apply, SpecEnv.insert_apply, memcpySpec, CallSpec.of_ext]
  dsimp only [s0]
  vc_unfold
  refine ⟨copyLoopInv_init true h0 hd hl hstop (by omega) (by omega), ?_⟩
  intro n s1 ⟨b1, o0, outOff1, fromOff1, stopOff1, dist1, len1, curPos,
    hs0_eq, hs1_regs, hs1_stk, hs1_os, _, _, _, _, hle0, hlt_stop, hn, hout1, hfrom1_fn, hcb_pres⟩
  have hfrom1 := hfrom1_fn rfl
  have heq_s0 : b1 = b ∧ o0 = outOff0 ∧ stopOff1 = stopOff ∧ dist1 = dist ∧ len1 = len := by
    simp only [List.cons.injEq, Prod.mk.injEq] at hs0_eq
    rcases hs0_eq with ⟨⟨_, hso, _⟩, _, ⟨_, hlen, _⟩, ⟨_, hdist, _⟩, ⟨_, hoo, _⟩, _⟩
    exact ⟨by cases hoo; rfl, by cases hoo; rfl, by cases hso; rfl, by cases hdist; rfl, by cases hlen; rfl⟩
  obtain ⟨hb_eq, ho_eq, hst_eq, hd_eq, hl_eq⟩ := heq_s0
  subst b1 o0 stopOff1 dist1 len1
  rcases s1 with ⟨regs1, stk1, mem1, os1⟩
  dsimp only at hs1_regs hs1_stk hs1_os
  subst hs1_regs hs1_stk
  rcases hs1_os with rfl
  obtain ⟨hcb1, hmut1⟩ := hcb_pres beg0 cap0 hbeg0 hcap0 hcb0
  have hcb_lt_b : b < mem1.nextBlock := hcb1.lt_nextBlock
  generalize hcontracts_eq : (inffastBaseSpecs h userExt).toContracts = contracts
  rw [hcontracts_eq] at hcontracts_memcpy
  vc_unfold
  have hsz_u8 : max 1 (sizeofTy prog.tags zU8Ty) < ptrDiffLimit := sizeofTy_zU8_lt prog.tags
  have hal_u8 : 0 < max 1 (alignofTy prog.tags zU8Ty) := alignofTy_zU8_pos prog.tags
  refine ⟨hsz_u8, hal_u8, fun vBid hvle base hba => ?_⟩
  have hne_vb : vBid ≠ b := Nat.ne_of_gt (Nat.lt_of_lt_of_le hcb_lt_b hvle)
  have hnone_v : mem1.blocks vBid = none := mem1.fresh vBid hvle
  let m2 := allocAt mem1 vBid hvle (max 1 (sizeofTy prog.tags zU8Ty))
    (max 1 (alignofTy prog.tags zU8Ty)) .rw .stack base (fun _ => .undef) hsz_u8 hal_u8 hba
  have hm2_blkV : m2.blocks vBid = some ⟨max 1 (sizeofTy prog.tags zU8Ty),
      max 1 (alignofTy prog.tags zU8Ty), .rw, .stack, base, (fun _ => .undef), hsz_u8, hal_u8, hba⟩ :=
    allocAt_blocks_eq mem1 vBid hvle _ _ _ _ _ _ hsz_u8 hal_u8 hba
  have hsz_eq : max 1 (sizeofTy prog.tags zU8Ty) = 8 := sizeofTy_zU8 prog.tags
  have hal_eq : max 1 (alignofTy prog.tags zU8Ty) = 8 := alignofTy_zU8 prog.tags
  have hslot2 : StackU64Slot m2 vBid := ⟨_, hm2_blkV, hsz_eq, hal_eq, rfl, rfl, by rw [← hal_eq]; exact hba⟩
  have hm2_other : ∀ x, x ≠ vBid → m2.blocks x = mem1.blocks x := fun x hx =>
    allocAt_blocks_ne mem1 vBid hvle _ _ _ _ _ _ hsz_u8 hal_u8 hba hx
  have hm2_next : mem1.nextBlock ≤ m2.nextBlock := Nat.le_trans hvle (by simp [m2])
  -- `memcpy(&v, from, 8);`
  vc_unfold; vc_unfold
  rw [globalEnv_lookup_memcpy h, enumConst_memcpy h, h.prog_fnProtos_memcpy]
  vc_unfold; vc_unfold
  rw [hcontracts_memcpy]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [memcpySpec, CallSpec.of_ext]
  rw [coerceCallArgs_memcpy]
  dsimp only
  have hfrom1_pos : fromOff1.toInt = ((curPos - dist.toNat : Nat) : Int) := by omega
  have hcb2_base : CursorBuf m2 b beg0 curPos cap0 := hcb1.blocks_eq (hm2_other b hne_vb.symm)
  obtain ⟨bs_v, hbs_rd, hbs_len, hbs_concr⟩ := hcb2_base.readBytes_partial (n := 8) hfrom1_pos (by omega)
  have hdis1 : Libc.ptrDisjointOrEq vBid 0 b fromOff1 8 = true := by
    simp [Libc.ptrDisjointOrEq, hne_vb]
  refine ⟨⟨vBid, b, 0, fromOff1, 8, bs_v, (by simp only [IntKind.signed, ↓reduceIte]; rfl),
    hdis1, hbs_rd, hslot2.validWritableRange_8⟩, ?_⟩
  intro rv m3 os3 ⟨bd1, bs1, od1, os_1, n1, hargs1, _, hos3, hm3_next, hm3_other, hm3_wr⟩
  cases hargs1
  rcases hos3 with rfl
  rcases hslot2 with ⟨blkV2, hbV2, hszV2, halV2, hpermV2, hkindV2, hbaV2⟩
  obtain ⟨blkV3, hbV3, hwaV3⟩ := hm3_wr blkV2 bs_v hbV2 hbs_rd
  have hslot3 : StackU64Slot m3 vBid :=
    ⟨blkV3, hbV3, hwaV3.1.1.symm ▸ hszV2, hwaV3.1.2.1.symm ▸ halV2,
     hwaV3.1.2.2.1.symm ▸ hpermV2, hwaV3.1.2.2.2.1.symm ▸ hkindV2, hwaV3.1.2.2.2.2.symm ▸ hbaV2⟩
  have hm3_rd_v : m3.readBytes vBid 0 8 = some bs_v := by
    have hin_v : Mem.inBounds blkV2 0 bs_v.length = true := by
      rw [hbs_len, inBounds_iff]
      exact ⟨by decide, by rw [hszV2]; decide⟩
    simpa [hbs_len] using hwaV3.readBytes_same hbV3 hin_v
  have hcb3_base : CursorBuf m3 b beg0 curPos cap0 :=
    hcb2_base.blocks_eq (hm3_other b hne_vb.symm)
  -- `memcpy(out, &v, 8);`
  vc_unfold; vc_unfold
  rw [globalEnv_lookup_memcpy h, enumConst_memcpy h, h.prog_fnProtos_memcpy]
  vc_unfold; vc_unfold
  rw [coerceCallArgs_memcpy]
  dsimp only
  have hdis2 : Libc.ptrDisjointOrEq b outOff1 vBid 0 8 = true := by
    simp [Libc.ptrDisjointOrEq, hne_vb.symm]
  refine ⟨⟨b, vBid, outOff1, 0, 8, bs_v,
    (by simp only [IntKind.signed, ↓reduceIte]; rfl),
    hdis2, hm3_rd_v, hcb3_base.validWritableRange hout1 (by simp; omega)⟩, ?_⟩
  intro rv2 m4 os4 ⟨bd2, bs2, od2, os_2, n2, hargs2, _, hos4, hm4_next, hm4_other, hm4_wr⟩
  cases hargs2
  rcases hos4 with rfl
  have hbV4 : m4.blocks vBid = some blkV3 := (hm4_other vBid hne_vb).trans hbV3
  have hkindV3 : blkV3.kind = .stack := hwaV3.1.2.2.2.1.symm ▸ hkindV2
  have hother_m4 : ∀ x, x ≠ vBid → x ≠ b → m4.blocks x = mem1.blocks x := fun x hxv hxb => by
    rw [hm4_other x hxb, hm3_other x hxv, hm2_other x hxv]
  have hpres_4 : ∀ beg cap,
      beg + dist.toNat ≤ outOff0.toInt.toNat →
      outOff0.toInt.toNat + len.toNat + 15 ≤ cap →
      CursorBuf m b beg outOff0.toInt.toNat cap →
      CursorBuf (m4.freeStack [vBid]) b beg (curPos + dist.toNat) cap ∧
      MemMutRange m (m4.freeStack [vBid]) b outOff0.toInt.toNat cap := by
    intro beg cap hbeg hcap hcb
    obtain ⟨hcb_s1, hmut_s1⟩ := hcb_pres beg cap hbeg hcap hcb
    dsimp only at hcb_s1 hmut_s1
    rcases hcb_s1 with ⟨blk1, hb1, hp1, h1, h2, h3, h4⟩
    have hb1_m3 : m3.blocks b = some blk1 := by
      rw [hm3_other b hne_vb.symm, hm2_other b hne_vb.symm]; exact hb1
    have hm3_rd_v' : m3.readBytes vBid 0 8 = some bs_v := hm3_rd_v
    obtain ⟨blk4, hb4, hwa4⟩ := hm4_wr blk1 bs_v hb1_m3 hm3_rd_v'
    have hconcr_dist : ∀ j < dist.toNat, ∃ u : UInt8, bs_v[j]? = some (.byte u) := fun j hj =>
      hbs_concr j (by omega) (by omega) (by omega)
    have hcb3_s1 : CursorBuf m3 b beg curPos cap :=
      CursorBuf.blocks_eq ⟨blk1, hb1, hp1, h1, h2, h3, h4⟩
        (by rw [hm3_other b hne_vb.symm, hm2_other b hne_vb.symm])
    have hcb4 := CursorBuf.write_advance hcb3_s1 hb1_m3 hb4 hwa4 hout1
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega) hconcr_dist
    refine ⟨hcb4.freeStack_ne (by simp [hne_vb.symm]), ?_⟩
    refine MemMutRange.trans hmut_s1 (MemMutRange.freeStack_fresh hnone_v hne_vb
      (Nat.le_trans hm2_next (Nat.le_trans hm3_next hm4_next)) hother_m4 ?_ ⟨blkV3, hbV4, hkindV3⟩)
    intro blk_s1 hb_s1
    rw [hb1] at hb_s1; cases hb_s1
    refine ⟨blk4, hb4, hwa4.1, fun i hi => ?_⟩
    have hnat : outOff1.toInt.toNat = curPos := by omega
    have hbi := hwa4.2 i
    rw [hnat, hbs_len] at hbi
    have hnot : ¬ (curPos ≤ i ∧ i < curPos + 8) := by omega
    simpa [hnot] using hbi
  obtain ⟨hcb4_base, _⟩ := hpres_4 beg0 cap0 hbeg0 hcap0 hcb0
  have hcb4_m4 : CursorBuf m4 b beg0 curPos cap0 := by
    rcases hcb3_base with ⟨blk3, hb3, hp3, h13, h23, h33, h43⟩
    have hm3_rd_v' : m3.readBytes vBid 0 8 = some bs_v := hm3_rd_v
    obtain ⟨blk4, hb4, hwa4⟩ := hm4_wr blk3 bs_v hb3 hm3_rd_v'
    exact CursorBuf.write_advance (k := dist.toNat) ⟨blk3, hb3, hp3, h13, h23, h33, h43⟩ hb3 hb4 hwa4 hout1
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
      (fun j hj => hbs_concr j (by omega) (by omega) (by omega))
      |>.shrink_cur (by omega) (by omega)
  -- Step `out += dist; from += dist;`
  have hadd_out := hcb4_m4.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags)
    (off := outOff1) (el := .int .u8) hout1 (k := dist.toNat) (by omega) rfl
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, u8PtrTy, CTy.isPtr, CTy.unqual,
    Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  rw [hadd_out]
  dsimp only [Option.map]
  vc_unfold
  refine ⟨Or.inr ⟨b, _, rfl⟩, fun outOff' houtOff' => ?_⟩
  subst outOff'
  vc_unfold; vc_unfold
  have hout' : (Int64.ofInt (outOff1.toInt + dist.toNat)).toInt = ((curPos + dist.toNat : Nat) : Int) := by
    rw [int64_ofInt_toInt (by omega) (by omega)]; omega
  have hadd_from := hcb4_m4.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags)
    (off := fromOff1) (el := .int .u8) hfrom1_pos (k := dist.toNat) (by omega) rfl
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, CTy.isPtr, CTy.unqual,
    Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  rw [hadd_from]
  dsimp only [Option.map]
  vc_unfold
  refine ⟨Or.inr ⟨b, _, rfl⟩, fun fromOff' hfromOff' => ?_⟩
  subst fromOff'
  have hfrom' : (Int64.ofInt (fromOff1.toInt + dist.toNat)).toInt =
      ((curPos + dist.toNat : Nat) : Int) - dist.toNat := by
    rw [int64_ofInt_toInt (by omega) (by omega)]; omega
  refine copyLoop_after_step true
    (prog := prog) (cfg := zlibPointerConfig)
    (contracts := contracts) (baseEnv := prog.globalEnv)
    (curPos' := curPos + dist.toNat)
    (outOff' := Int64.ofInt (outOff1.toInt + dist.toNat))
    (fromOff' := Int64.ofInt (fromOff1.toInt + dist.toNat)) (n := n)
    (s0 := s0)
    (s' := { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                       ("from", .ptr b (Int64.ofInt (fromOff1.toInt + dist.toNat)), u8PtrTy),
                       ("len", .int .u32 len, .int .u32),
                       ("dist", .int .u32 dist, .int .u32),
                       ("out", .ptr b (Int64.ofInt (outOff1.toInt + dist.toNat)), u8PtrTy) ],
             stack := [], mem := m4.freeStack [vBid], os := _ })
    (h0 := h0) (hd := hd) (hl := hl) (hstop := hstop)
    rfl rfl rfl rfl
    (by omega) (by omega) (by omega) hout' (fun _ => hfrom')
    hpres_4 ⟨beg0, cap0, hbeg0, hcap0, hcb4_base⟩
    (fun hfin => hexit _ (by simp [RegEnv.lookup]) rfl rfl hfin)

theorem copy_back_short_loop_vc_unfolded {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {b : BlockId} {outOff0 stopOff : Int64} {dist len : BitVec IntKind.u32.bits}
    {m : Mem} {os : OSState}
    {kNormal : SymState → Prop} {kReturn : Val → Mem → OSState → Prop}
    {kGoto : String → SymState → Prop}
    (hdist_lo : 2 ≤ dist.toNat) (hdist_hi : dist.toNat < 8)
    (h0 : 0 ≤ outOff0.toInt) (hd : 1 ≤ dist.toNat) (hl : 1 ≤ len.toNat)
    (hstop : stopOff.toInt = outOff0.toInt + len.toNat)
    (hpre_cb : ∃ beg cap, beg + dist.toNat ≤ outOff0.toInt.toNat ∧
      outOff0.toInt.toNat + len.toNat + 15 ≤ cap ∧
      CursorBuf m b beg outOff0.toInt.toNat cap)
    (hexit : ∀ s',
      s'.regs.lookup "stop" = some (.ptr b stopOff, u8PtrTy) →
      s'.stack = [] → s'.os = os →
      (∀ beg cap,
        beg + dist.toNat ≤ outOff0.toInt.toNat →
        outOff0.toInt.toNat + len.toNat + 15 ≤ cap →
        CursorBuf m b beg outOff0.toInt.toNat cap →
        CursorBuf s'.mem b beg (outOff0.toInt.toNat + len.toNat) cap ∧
        MemMutRange m s'.mem b outOff0.toInt.toNat cap) →
      kNormal s') :
    CopyLoopInv true
        { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                    ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                    ("len", .int .u32 len, .int .u32),
                    ("dist", .int .u32 dist, .int .u32),
                    ("out", .ptr b outOff0, u8PtrTy) ]
          stack := [], mem := m, os := os }
        (copyLoopMeas
          { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                      ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                      ("len", .int .u32 len, .int .u32),
                      ("dist", .int .u32 dist, .int .u32),
                      ("out", .ptr b outOff0, u8PtrTy) ]
            stack := [], mem := m, os := os })
        { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                    ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                    ("len", .int .u32 len, .int .u32),
                    ("dist", .int .u32 dist, .int .u32),
                    ("out", .ptr b outOff0, u8PtrTy) ]
          stack := [], mem := m, os := os } ∧
    ∀ n s1,
      CopyLoopInv true
          { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                      ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                      ("len", .int .u32 len, .int .u32),
                      ("dist", .int .u32 dist, .int .u32),
                      ("out", .ptr b outOff0, u8PtrTy) ]
            stack := [], mem := m, os := os }
          n s1 →
      vcStmtGen true prog zlibPointerConfig (inffastBaseSpecs h userExt).toContracts
        prog.globalEnv u8PtrTy
        { normal := fun s2 =>
            vcExprR prog zlibPointerConfig (inffastBaseSpecs h userExt).toContracts
              prog.globalEnv s2 [] [] (.binary .lt (.var "out") (.var "stop"))
              fun vc _ s3 _ _ =>
                vcBranch vc
                  (copyLoopMeas s3 < n ∧
                    CopyLoopInv true
                      { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                                  ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                                  ("len", .int .u32 len, .int .u32),
                                  ("dist", .int .u32 dist, .int .u32),
                                  ("out", .ptr b outOff0, u8PtrTy) ]
                        stack := [], mem := m, os := os }
                      (copyLoopMeas s3) s3)
                  (kNormal s3),
          onBreak := kNormal,
          onContinue := fun s2 =>
            vcExprR prog zlibPointerConfig (inffastBaseSpecs h userExt).toContracts
              prog.globalEnv s2 [] [] (.binary .lt (.var "out") (.var "stop"))
              fun vc _ s3 _ _ =>
                vcBranch vc
                  (copyLoopMeas s3 < n ∧
                    CopyLoopInv true
                      { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                                  ("from", .ptr b (Int64.ofInt (outOff0.toInt - dist.toNat)), u8PtrTy),
                                  ("len", .int .u32 len, .int .u32),
                                  ("dist", .int .u32 dist, .int .u32),
                                  ("out", .ptr b outOff0, u8PtrTy) ]
                        stack := [], mem := m, os := os }
                      (copyLoopMeas s3) s3)
                  (kNormal s3),
          onReturn := kReturn,
          onGoto := fun lbl s3 => kGoto lbl s3 }
        s1 (.block
          [ .stackDecl { name := "v", ty := zU8Ty },
            .expr ((CExpr.var "memcpy").call [(CExpr.var "v").addrOf, .var "from", .lit 8]),
            .expr ((CExpr.var "memcpy").call [.var "out", (CExpr.var "v").addrOf, .lit 8]),
            .expr (.assign .addEq (.var "out") (.var "dist")),
            .expr (.assign .addEq (.var "from") (.var "dist")) ]) := by
  let k : ContPost :=
    { normal := kNormal, onBreak := fun _ => False, onContinue := fun _ => False,
      onReturn := kReturn, onGoto := kGoto }
  have hv := copy_back_short_loop_vc h userExt (k := k) hdist_lo hdist_hi h0 hd hl hstop hpre_cb hexit
  have hno_lbl : ∀ lbl, AnnStmt.annHasLabel lbl
      (.block
        [ .stackDecl { name := "v", ty := zU8Ty },
          .expr ((CExpr.var "memcpy").call [(CExpr.var "v").addrOf, .var "from", .lit 8]),
          .expr ((CExpr.var "memcpy").call [.var "out", (CExpr.var "v").addrOf, .lit 8]),
          .expr (.assign .addEq (.var "out") (.var "dist")),
          .expr (.assign .addEq (.var "from") (.var "dist")) ]) = false := fun _ => rfl
  simpa only [k, vcStmt_eq_vcStmtGen, vcStmtGen_doWhileLoop_mk, contPost_normal_mk,
    contPost_onBreak_mk, contPost_onContinue_mk, contPost_onReturn_mk, contPost_onGoto_mk,
    ↓reduceIte, hno_lbl, beq_self_eq_true, true_and] using hv

theorem run_orEq_shl_vc_body {prog : Prog} {cfg : PointerConfig}
    {m : Mem} {runBid : BlockId} {v : BitVec IntKind.u64.bits} {sh : Nat}
    {Pnone : Val → CTy → Prop}
    (hsh_lo : 0 ≤ (sh : Int)) (hsh_hi : (sh : Int) < 64)
    (hslot : StackU64Slot m runBid)
    (hrd : Sem.readVal prog.tags m runBid 0 zU8Ty = some (.int .u64 v))
    (K0 : Mem → Prop)
    (hk0 : ∀ m' (v' : BitVec IntKind.u64.bits),
      m'.nextBlock = m.nextBlock →
      (∀ x, x ≠ runBid → m'.blocks x = m.blocks x) →
      StackU64Slot m' runBid →
      Sem.readVal prog.tags m' runBid 0 zU8Ty = some (.int .u64 v') →
      (∃ bs, m'.readBytes runBid 0 8 = some bs ∧ bs.length = 8 ∧
        ∀ x ∈ bs, ∃ u : UInt8, x = .byte u) →
      K0 m') :
    (∃ blk, m.blocks runBid = some blk) ∧
      match Sem.readVal prog.tags m runBid 0 zU8Ty with
      | some rv =>
        vcBinary cfg prog.tags m .shl rv (.int .u64) (.int .i32 (BitVec.ofInt IntKind.i32.bits (sh : Int))) (.int .i32)
          fun rv rt =>
            (∃ blk, m.blocks runBid = some blk) ∧
              match Sem.readVal prog.tags m runBid 0 zU8Ty with
              | none => Pnone rv rt
              | some oldV =>
                vcBinary cfg prog.tags m .bitOr oldV zU8Ty rv rt fun rawV _ =>
                  vcCast m zU8Ty rawV fun cv _ =>
                    ValScalarTyped zU8Ty cv ∧
                      match Sem.writeVal m runBid 0 zU8Ty cv with
                      | some m' => K0 m'
                      | none => False
      | none => False := by
  rcases hslot with ⟨blkR, hbR, hszR, halR, hpermR, hkindR, hbaR⟩
  have hslot' : StackU64Slot m runBid := ⟨blkR, hbR, hszR, halR, hpermR, hkindR, hbaR⟩
  refine ⟨⟨blkR, hbR⟩, ?_⟩
  rw [hrd]
  vc_unfold
  have hsh_lt : sh < 2 ^ 31 := by omega
  have hbv_i32 : (BitVec.ofNat IntKind.i32.bits sh).toInt = (sh : Int) := by
    change (BitVec.ofInt 32 (sh : Int)).toInt = (sh : Int)
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨⟨by simp [hbv_i32, hsh_lo], by simp [hbv_i32, hsh_hi]⟩, ?_⟩
  refine ⟨⟨blkR, hbR⟩, ?_⟩
  vc_unfold
  have hsh_nat : (BitVec.ofInt IntKind.i32.bits (sh : Int)).toInt.toNat = sh := by
    change (BitVec.ofInt 32 (sh : Int)).toInt.toNat = sh
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega
  have hbv_sh : (BitVec.ofInt 64 (v.toNat : Int) <<< (BitVec.ofInt IntKind.i32.bits (sh : Int)).toInt.toNat) =
      v <<< sh := by
    rw [hsh_nat]
    change BitVec.ofInt IntKind.u64.bits (v.toNat : Int) <<< sh = v <<< sh
    rw [bitVec_ofInt_toNat]
  obtain ⟨m', hwr', hm'_next, hm'_other, hslot'', hrd', hbs'⟩ :=
    hslot'.writeVal_u64 (tags := prog.tags) (ty := zU8Ty) rfl rfl (v ||| v <<< sh)
  refine ⟨?_, ?_⟩
  · rw [hsh_nat]
    exact ⟨_, rfl⟩
  · rw [hsh_nat, hwr']
    exact hk0 m' (v ||| v <<< sh) hm'_next hm'_other hslot'' hrd' hbs'

theorem run_orEq_shl_vc {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {m : Mem} {os : OSState} {regs : RegEnv}
    {runBid : BlockId} {v : BitVec IntKind.u64.bits} {sh : Nat}
    (hsh_lo : 0 ≤ (sh : Int)) (hsh_hi : (sh : Int) < 64)
    (hregs : regs.lookup "run" = none)
    (hslot : StackU64Slot m runBid)
    (hrd : Sem.readVal prog.tags m runBid 0 zU8Ty = some (.int .u64 v))
    (K0 : SymState → List String → List (BlockId × Int64 × Nat) → Prop)
    (hk0 : ∀ m' (v' : BitVec IntKind.u64.bits) mh,
      m'.nextBlock = m.nextBlock →
      (∀ x, x ≠ runBid → m'.blocks x = m.blocks x) →
      StackU64Slot m' runBid →
      Sem.readVal prog.tags m' runBid 0 zU8Ty = some (.int .u64 v') →
      (∃ bs, m'.readBytes runBid 0 8 = some bs ∧ bs.length = 8 ∧
        ∀ x ∈ bs, ∃ u : UInt8, x = .byte u) →
      K0 { regs := regs, stack := [("run", runBid, zU8Ty)], mem := m', os := os } [] mh) :
    vcExprDiscard prog cfg contracts baseEnv
      { regs := regs, stack := [("run", runBid, zU8Ty)], mem := m, os := os } [] []
      (.assign .orEq (.var "run") (.binary .shl (.var "run") (.lit (sh : Int)))) K0 := by
  vc_unfold
  rw [hregs]
  vc_unfold
  rw [hregs]
  vc_unfold
  vc_unfold
  exact run_orEq_shl_vc_body hsh_lo hsh_hi hslot hrd
    (fun m' => K0 { regs := regs, stack := [("run", runBid, zU8Ty)], mem := m', os := os } []
      [(runBid, 0, sizeofTy prog.tags zU8Ty)])
    (fun m' v' hm'_next hm'_other hslot'' hrd' hbs' =>
      hk0 m' v' _ hm'_next hm'_other hslot'' hrd' hbs')

set_option maxHeartbeats 400000 in
theorem copy_back_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inffastBaseSpecs h userExt) inffastTU_fn_copy_back copyBackAnn
      CopyBackPre CopyBackPost := by
  rw [vcFn_nonVoid (ty := u8PtrTy) rfl rfl rfl]
  intro m os args _ _ ⟨b, outOff, dist, len, beg0, cap0, hargs, h0, hd, hl, hbeg0, hcap0, hcb0⟩
  subst hargs
  have hlt63 : cap0 < 2 ^ 63 := by
    rcases hcb0 with ⟨blk0, _, _, _, _, hcs0, _⟩
    have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
  dsimp only [inffastTU_fn_copy_back, copyBackAnn]
  rw [h.prog_fnStatics_copy_back]
  vc_unfold; vc_unfold; vc_unfold
  -- 1. `from = out - dist; stop = out + len;`
  rw [vcBinary_ptr_sub_int (k2 := .u32) (bv2 := dist)]
  have hsub_from := hcb0.evalPtrSub_nat (cfg := zlibPointerConfig) (tags := prog.tags)
    (off := outOff) (el := .int .u8) (pos := outOff.toInt.toNat) (by omega) (k := dist.toNat) (by omega) (by omega) rfl
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, u8PtrTy, CTy.isPtr, CTy.unqual,
    Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  rw [hsub_from]
  dsimp only [Option.map]
  vc_unfold
  refine ⟨sizeofTy_u8Ptr_lt prog.tags, alignofTy_u8Ptr_pos prog.tags, Or.inr ⟨b, _, rfl⟩,
    fun fromOff' hfromOff' => ?_⟩
  subst fromOff'
  vc_unfold; vc_unfold; vc_unfold
  unfold vcBinary
  simp only [CTy.intKind?]
  have hadd_stop := hcb0.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags)
    (off := outOff) (el := .int .u8) (pos := outOff.toInt.toNat) (by omega) (k := len.toNat) (by omega) rfl
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, CTy.isPtr, CTy.unqual,
    Bool.false_eq_true, ↓reduceIte]
  rw [hadd_stop]
  dsimp only [Option.map]
  vc_unfold
  refine ⟨sizeofTy_u8Ptr_lt prog.tags, alignofTy_u8Ptr_pos prog.tags, Or.inr ⟨b, _, rfl⟩,
    fun stopOff' hstopOff' => ?_⟩
  subst stopOff'
  vc_unfold
  let fromOff0 := Int64.ofInt (outOff.toInt - dist.toNat)
  let stopOff := Int64.ofInt (outOff.toInt + len.toNat)
  have hstop_int : stopOff.toInt = outOff.toInt + len.toNat :=
    int64_ofInt_toInt (by omega) (by omega)
  have hfrom0_int : fromOff0.toInt = outOff.toInt - dist.toNat :=
    int64_ofInt_toInt (by omega) (by omega)
  have hret_stop : ∀ (m' : Mem) (os' : OSState) (regs' : RegEnv),
      regs'.lookup "stop" = some (.ptr b stopOff, u8PtrTy) →
      os' = os →
      (∀ beg cap,
        beg + dist.toNat ≤ outOff.toInt.toNat →
        outOff.toInt.toNat + len.toNat + 15 ≤ cap →
        CursorBuf m b beg outOff.toInt.toNat cap →
        CursorBuf m' b beg (outOff.toInt.toNat + len.toNat) cap ∧
        MemMutRange m m' b outOff.toInt.toNat cap) →
      CopyBackPost m os [.ptr b outOff, .int .u32 dist, .int .u32 len] (.ptr b stopOff) m' os' := by
    intro m' os' _ _ hos' hfin
    refine ⟨b, outOff, dist, len, rfl, rfl, hos', fun beg cap _ _ _ hbeg hcap hcb => hfin beg cap hbeg hcap hcb⟩
  -- 2. Branch 1: `if (dist >= 16)`
  have h16 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16).toInt).toNat = 16 := rfl
  rw [h16]
  by_cases hge16 : 16 ≤ dist.toNat
  · have hge16' : (dist.toNat : Int) ≥ ((16 : Nat) : Int) := Int.ofNat_le.mpr hge16
    simp only [hge16', decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hbad => False.elim (by revert hbad; decide)⟩
    refine copy_back_direct_loop_vc_unfolded h userExt (os := os)
      (stopOff := Int64.ofInt (outOff.toInt + len.toNat)) 16 hge16 (by decide) (by decide)
      h0 hd hl hstop_int ⟨beg0, cap0, hbeg0, hcap0, hcb0⟩ ?_
    intro s' hstop_lu hstk_nil hos_eq hfin
    rcases s' with ⟨regs', stk', mem', os'⟩
    dsimp only at hstop_lu hstk_nil hos_eq
    subst hstk_nil hos_eq
    vc_unfold; rw [hstop_lu]; vc_unfold
    exact hret_stop mem' os' regs' hstop_lu rfl hfin
  · have hlt16' : ¬ ((dist.toNat : Int) ≥ ((16 : Nat) : Int)) := by omega
    simp only [hlt16', decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hbad => False.elim (by revert hbad; decide), fun _ => ?_⟩
    -- 3. Branch 2: `if (dist >= 8)`
    vc_unfold; vc_unfold; vc_unfold
    dsimp only [vcIntBinOp]
    vc_unfold
    have h8 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt).toNat = 8 := rfl
    rw [h8]
    by_cases hge8 : 8 ≤ dist.toNat
    · have hge8' : (dist.toNat : Int) ≥ ((8 : Nat) : Int) := Int.ofNat_le.mpr hge8
      simp only [hge8', decide_true, ↓reduceIte]
      refine ⟨fun _ => ?_, fun hbad => False.elim (by revert hbad; decide)⟩
      refine copy_back_direct_loop_vc_unfolded h userExt (os := os)
        (stopOff := Int64.ofInt (outOff.toInt + len.toNat)) 8 hge8 (by decide) (by decide)
        h0 hd hl hstop_int ⟨beg0, cap0, hbeg0, hcap0, hcb0⟩ ?_
      intro s' hstop_lu hstk_nil hos_eq hfin
      rcases s' with ⟨regs', stk', mem', os'⟩
      dsimp only at hstop_lu hstk_nil hos_eq
      subst hstk_nil hos_eq
      vc_unfold; rw [hstop_lu]; vc_unfold
      exact hret_stop mem' os' regs' hstop_lu rfl hfin
    · have hlt8' : ¬ ((dist.toNat : Int) ≥ ((8 : Nat) : Int)) := by omega
      simp only [hlt8', decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hbad => False.elim (by revert hbad; decide), fun _ => ?_⟩
      -- 4. Branch 3: `if (dist == 1)`
      vc_unfold; vc_unfold; vc_unfold
      have h1 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = 1 := rfl
      rw [h1]
      by_cases heq1 : dist.toNat = 1
      · have heq1' : ((dist.toNat : Int) == ((1 : Nat) : Int)) = true := by rw [heq1]; decide
        simp only [heq1', decide_true, ↓reduceIte]
        refine ⟨fun _ => ?_, fun hbad => False.elim (by revert hbad; decide)⟩
        rcases hcb0 with ⟨blk0, hb0, hp0, h10, h20, h30, h40⟩
        have hcb0' : CursorBuf m b beg0 outOff.toInt.toNat cap0 := ⟨blk0, hb0, hp0, h10, h20, h30, h40⟩
        refine ⟨⟨blk0, hb0⟩, ?_⟩
        obtain ⟨u0, hrd_u0⟩ := hcb0'.readByte (tags := prog.tags) (off := fromOff0) (el := .int .u8)
          (pos := outOff.toInt.toNat - dist.toNat) (by rw [hfrom0_int]; omega) (by omega) (by omega) rfl
        rw [hrd_u0]
        vc_unfold
        have hsz_u8 : max 1 (sizeofTy prog.tags zU8Ty) < ptrDiffLimit := sizeofTy_zU8_lt prog.tags
        have hal_u8 : 0 < max 1 (alignofTy prog.tags zU8Ty) := alignofTy_zU8_pos prog.tags
        refine ⟨hsz_u8, hal_u8, ⟨_, rfl⟩, fun runBid hrun_le base hba => ?_⟩
        have hne_rb : runBid ≠ b := Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb0) hrun_le)
        have hnone_r : m.blocks runBid = none := m.fresh runBid hrun_le
        let v0 : BitVec IntKind.u64.bits := BitVec.ofInt IntKind.u64.bits (valIntNum .u8 (u0.toBitVec : BitVec IntKind.u8.bits))
        obtain ⟨m1, hwr1, hm1_next, hm1_other, hslot1, hrd1_run, _⟩ :=
          writeVal_allocAt_u64 (tags := prog.tags) hrun_le (ty := zU8Ty) rfl hba v0
        have hwr1' : Sem.writeVal
            (allocAt m runBid hrun_le (max 1 (sizeofTy prog.tags zU8Ty)) (max 1 (alignofTy prog.tags zU8Ty))
              .rw .stack base (fun _ => .undef) hsz_u8 hal_u8 hba)
            runBid 0 (CTy.typedef "Z_U8" (.int .u64))
            (Sem.ofIntCast .u64 (valIntNum .u8 (u0.toBitVec : BitVec IntKind.u8.bits))) = some m1 := hwr1
        rw [hwr1']
        dsimp only
        refine run_orEq_shl_vc_body (sh := 8) (by decide) (by decide) hslot1 hrd1_run _
          fun m2 v2 hm2_next hm2_other hslot2 hrd2 _ => ?_
        vc_unfold
        refine run_orEq_shl_vc_body (sh := 16) (by decide) (by decide) hslot2 hrd2 _
          fun m3 v3 hm3_next hm3_other hslot3 hrd3 _ => ?_
        vc_unfold; vc_unfold; vc_unfold
        refine run_orEq_shl_vc_body (sh := 32) (by decide) (by decide) hslot3 hrd3 _
          fun m4 v4 hm4_next hm4_other hslot4 hrd4 ⟨bs_run, hbs_run, hbs_len, hbs_concr⟩ => ?_
        have hm4_other_m : ∀ x, x ≠ runBid → m4.blocks x = m.blocks x := fun x hne => by
          rw [hm4_other x hne, hm3_other x hne, hm2_other x hne, hm1_other x hne]
        have hm4_next_m : m.nextBlock ≤ m4.nextBlock := by
          rw [hm4_next, hm3_next, hm2_next, hm1_next]
          exact Nat.le_trans hrun_le (Nat.le_succ runBid)
        rcases hslot4 with ⟨blkR4, hbR4, hszR4, halR4, hpermR4, hkindR4, hbaR4⟩
        -- Loop: `do { memcpy(out, &run, 8); out += 8; } while (out < stop);`
        vc_unfold
        have hdist_bv1 : dist = 1 := BitVec.eq_of_toNat_eq heq1
        refine ⟨?_, ?_⟩
        · exact copyLoopInv_init false h0 hd hl hstop_int (by omega) (by omega)
        · intro n s1 ⟨b1, o0, outOff1, fromOff1, stopOff1, dist1, len1, curPos,
            hs0_eq, hs1_regs, hs1_stk, hs1_os, _, _, _, _, hle0, hlt_stop, hn, hout1, _, hcb_pres⟩
          have heq_s0 : b1 = b ∧ o0 = outOff ∧ stopOff1 = stopOff ∧ dist1 = dist ∧ len1 = len := by
            simp only [List.cons.injEq, Prod.mk.injEq] at hs0_eq
            rcases hs0_eq with ⟨⟨_, hso, _⟩, _, ⟨_, hlen, _⟩, ⟨_, hdist, _⟩, ⟨_, hoo, _⟩, _⟩
            exact ⟨by cases hoo; rfl, by cases hoo; rfl, by cases hso; rfl,
              by cases hdist; rfl, by cases hlen; rfl⟩
          obtain ⟨hb_eq, ho_eq, hst_eq, hd_eq, hl_eq⟩ := heq_s0
          subst b1 o0 stopOff1 dist1 len1
          have hcb_m4 : CursorBuf m4 b beg0 outOff.toInt.toNat cap0 :=
            hcb0'.blocks_eq (hm4_other_m b hne_rb.symm)
          obtain ⟨hcb1, hmut1⟩ := hcb_pres beg0 cap0 hbeg0 hcap0 hcb_m4
          rcases s1 with ⟨regs1, stk1, mem1, os1⟩
          dsimp only at hs1_regs hs1_stk hs1_os hcb1 hmut1
          subst hs1_regs hs1_stk hs1_os
          have hs1_run : mem1.blocks runBid = m4.blocks runBid := (hmut1.2.1 runBid hne_rb).symm ▸ rfl
          have hs1_rd_run : mem1.readBytes runBid 0 8 = some bs_run := by
            rwa [readBytes_of_blocks_eq hs1_run]
          vc_unfold; vc_unfold
          rw [globalEnv_lookup_memcpy h, enumConst_memcpy h, h.prog_fnProtos_memcpy]
          vc_unfold; vc_unfold
          simp only [inffastBaseSpecs, SpecEnv.insert_apply]
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          dsimp only [memcpySpec, CallSpec.of_ext]
          rw [coerceCallArgs_memcpy]
          dsimp only
          have hdis : Libc.ptrDisjointOrEq b outOff1 runBid 0 8 = true := by
            simp [Libc.ptrDisjointOrEq, hne_rb.symm]
          have hwr1 : Libc.validWritableRange mem1 b outOff1 8 = true :=
            hcb1.validWritableRange hout1 (by omega)
          refine ⟨⟨b, runBid, outOff1, 0, 8, bs_run, (by simp only [IntKind.signed, ↓reduceIte]; rfl),
            hdis, hs1_rd_run, hwr1⟩, ?_⟩
          intro rv m' os' ⟨bd, bsrc, od, os_, n2, hargs2, _, hos', hm'_next, hm'_other, hm'_wr⟩
          cases hargs2
          subst hos'
          have hpres_2 : ∀ beg cap,
              beg + dist.toNat ≤ outOff.toInt.toNat →
              outOff.toInt.toNat + len.toNat + 15 ≤ cap →
              CursorBuf m4 b beg outOff.toInt.toNat cap →
              CursorBuf m' b beg (curPos + 8) cap ∧
              MemMutRange m4 m' b outOff.toInt.toNat cap := by
            intro beg cap hbeg hcap hcb
            obtain ⟨hcb_s1, hmut_s1⟩ := hcb_pres beg cap hbeg hcap hcb
            rcases hcb_s1 with ⟨blk1, hb1, hp1, h1, h2, h3, h4⟩
            obtain ⟨blk2, hb2, hwa⟩ := hm'_wr blk1 bs_run hb1 hs1_rd_run
            refine ⟨CursorBuf.write_advance ⟨blk1, hb1, hp1, h1, h2, h3, h4⟩ hb1 hb2 hwa hout1
              (by omega) (by rw [hbs_len]; omega) (fun j hj => by
                have hmem : bs_run[j] ∈ bs_run := List.getElem_mem (by omega)
                obtain ⟨u, hu⟩ := hbs_concr bs_run[j] hmem
                exact ⟨u, by rw [List.getElem?_eq_getElem (by omega), hu]⟩), ?_⟩
            refine MemMutRange.trans hmut_s1 (MemMutRange.of_blockWrittenAt hm'_next hm'_other hout1 hle0 (by rw [hbs_len]; omega) ?_)
            intro blk hb_eq
            rw [hb1] at hb_eq; cases hb_eq
            exact ⟨blk2, hb2, hwa⟩
          obtain ⟨hcb2, _⟩ := hpres_2 beg0 cap0 hbeg0 hcap0 hcb_m4
          -- Step `out += 8;`
          vc_unfold; vc_unfold
          have hadd_out := hcb2.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags)
            (off := outOff1) (el := .int .u8) hout1 (k := 8) (by omega) rfl
          simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, u8PtrTy, CTy.isPtr, CTy.unqual,
            Bool.true_or, ↓reduceIte]
          rw [show (BitVec.ofInt IntKind.i32.bits 8).toInt = ((8 : Nat) : Int) from by decide, hadd_out]
          dsimp only [Option.map]
          vc_unfold
          refine ⟨Or.inr ⟨b, _, rfl⟩, fun outOff' houtOff' => ?_⟩
          subst outOff'
          have hout' : (Int64.ofInt (outOff1.toInt + (8 : Int))).toInt = ((curPos + 8 : Nat) : Int) := by
            rw [int64_ofInt_toInt (by omega) (by omega)]; omega
          refine copyLoop_after_step false
            (prog := prog) (cfg := zlibPointerConfig)
            (contracts := (inffastBaseSpecs h userExt).toContracts) (baseEnv := prog.globalEnv)
            (curPos' := curPos + 8)
            (outOff' := Int64.ofInt (outOff1.toInt + (8 : Int)))
            (fromOff' := fromOff1) (n := n)
            (s0 := { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                               ("from", .ptr b fromOff0, u8PtrTy),
                               ("len", .int .u32 len, .int .u32),
                               ("dist", .int .u32 dist, .int .u32),
                               ("out", .ptr b outOff, u8PtrTy) ],
                     stack := [("run", runBid, zU8Ty)], mem := m4, os := os' })
            (s' := { regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                               ("from", .ptr b fromOff1, u8PtrTy),
                               ("len", .int .u32 len, .int .u32),
                               ("dist", .int .u32 dist, .int .u32),
                               ("out", .ptr b (Int64.ofInt (outOff1.toInt + (8 : Int))), u8PtrTy) ],
                     stack := [("run", runBid, zU8Ty)], mem := m', os := os' })
            (h0 := h0) (hd := hd) (hl := hl) (hstop := hstop_int)
            rfl rfl rfl rfl
            (by omega) (by omega) (by omega) hout' (fun h => by cases h)
            hpres_2 ⟨beg0, cap0, hbeg0, hcap0, hcb2⟩
            (fun hfin => by
              vc_unfold; vc_unfold
              have hstk_r : ({ regs := [ ("stop", .ptr b stopOff, u8PtrTy),
                                         ("from", .ptr b fromOff1, u8PtrTy),
                                         ("len", .int .u32 len, .int .u32),
                                         ("dist", .int .u32 dist, .int .u32),
                                         ("out", .ptr b (Int64.ofInt (outOff1.toInt + (8 : Int))), u8PtrTy) ],
                               stack := [("run", runBid, zU8Ty)], mem := m', os := os' } : SymState).exitFn =
                  m'.freeStack [runBid] := rfl
              rw [hstk_r]
              refine hret_stop (m'.freeStack [runBid]) os' [("stop", .ptr b stopOff, u8PtrTy)] rfl rfl ?_
              intro beg cap hbeg hcap hcb
              have hcb_m4' : CursorBuf m4 b beg outOff.toInt.toNat cap :=
                hcb.blocks_eq (hm4_other_m b hne_rb.symm)
              obtain ⟨hcb_end, hmut_end⟩ := hfin beg cap hbeg hcap hcb_m4'
              refine ⟨hcb_end.freeStack_ne (by simp [hne_rb.symm]), ?_⟩
              refine MemMutRange.freeStack_fresh hnone_r hne_rb (Nat.le_trans hm4_next_m hmut_end.1)
                (fun x hxb hxb2 => by rw [hmut_end.2.1 x hxb2, hm4_other_m x hxb])
                (fun blk hb => hmut_end.2.2 blk (by rw [hm4_other_m b hne_rb.symm]; exact hb))
                ⟨blkR4, by rw [hmut_end.2.1 runBid hne_rb]; exact hbR4, hkindR4⟩)
      · have hne1' : ((dist.toNat : Int) == ((1 : Nat) : Int)) = false :=
          Bool.eq_false_iff.mpr (by simp; omega)
        simp only [hne1', decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun hbad => False.elim (by revert hbad; decide), fun _ => ?_⟩
        -- 5. Branch 4: `2 ≤ dist < 8`
        have hdist_lo : 2 ≤ dist.toNat := by omega
        have hdist_hi : dist.toNat < 8 := by omega
        vc_unfold
        refine copy_back_short_loop_vc_unfolded h userExt (os := os)
          (stopOff := Int64.ofInt (outOff.toInt + len.toNat))
          hdist_lo hdist_hi h0 hd hl hstop_int ⟨beg0, cap0, hbeg0, hcap0, hcb0⟩ ?_
        intro s' hstop_lu hstk_nil hos_eq hfin
        rcases s' with ⟨regs', stk', mem', os'⟩
        dsimp only at hstop_lu hstk_nil hos_eq
        subst hstk_nil hos_eq
        vc_unfold; rw [hstop_lu]; vc_unfold
        exact hret_stop mem' os' regs' hstop_lu rfl hfin

noncomputable def copyBackSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    CallSpec prog zlibPointerConfig (zlibExt userExt) :=
  CallSpec.of_vcFn_frame (inffastBaseSpecs h userExt) inffastTU_fn_copy_back copyBackAnn
    CopyBackPre CopyBackPost h.prog_fns_copy_back copyBackAnn_erase
    (fun p hp => by
      simp only [inffastTU_fn_copy_back, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (fun _ _ _ _ m1 m2 _ hle heq ⟨b, outOff, dist, len, hargs, hrv, hos, hfn⟩ =>
      ⟨b, outOff, dist, len, hargs, hrv, hos, fun beg cap h0 hd hl hbeg hcap hcb =>
        let ⟨hc, hm⟩ := hfn beg cap h0 hd hl hbeg hcap hcb
        ⟨hc.blocks_eq (heq b), hm.post_ext hle heq⟩⟩)
    (fun bs _ habs hagree _ _ ⟨b, outOff, dist, len, beg, cap, hargs, h0, hd, hl, hbeg, hcap, hcb⟩ =>
      ⟨b, outOff, dist, len, beg, cap, hargs, h0, hd, hl, hbeg, hcap, hcb.of_regSlotExt habs hagree⟩)
    (fun bs _ habs hagree _ _ ⟨b, outOff, dist, len, beg0, cap0, hargs, h0, hd, hl, hbeg0, hcap0, hcb0⟩
        ⟨b', outOff', dist', len', hargs', _, _, hfn⟩ => by
      rw [hargs] at hargs'; cases hargs'
      rcases hcb0 with ⟨blk0, hb0, hp0, h10, h20, h30, h40⟩
      exact (hfn beg0 cap0 h0 hd hl hbeg0 hcap0
        ⟨blk0, (hagree b (fun hm => by rw [habs b hm] at hb0; cases hb0)).trans hb0, hp0, h10, h20, h30, h40⟩).2.post_stack hb0 habs)
    (fun bs hnb habs hagree _ _ _ ⟨b, outOff, dist, len, hargs, hrv, hos, hfn⟩ =>
      ⟨b, outOff, dist, len, hargs, hrv, hos, fun beg cap h0 hd hl hbeg hcap hcb => by
        rcases hcb with ⟨blk0, hb0, hp0, h10, h20, h30, h40⟩
        have hcb_clean : CursorBuf _ b beg outOff.toInt.toNat cap := ⟨blk0, hb0, hp0, h10, h20, h30, h40⟩
        have hcb_m : CursorBuf _ b beg outOff.toInt.toNat cap := hcb_clean.of_regSlotExt habs hagree
        have hnb_b : b ∉ bs := fun hm => by rw [habs b hm] at hb0; cases hb0
        obtain ⟨hc, hm⟩ := hfn beg cap h0 hd hl hbeg hcap hcb_m
        exact ⟨hc.blocks_eq (dropBlks_blocks_not_mem _ _ hnb_b), hm.post_drop hnb hb0 habs hagree⟩⟩)
    (copy_back_vcFn h userExt)

end Zlib.Proof
