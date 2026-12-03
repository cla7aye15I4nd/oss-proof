import Zlib.Proof.Gzlib.SeekBase

/-! # `gzseek64` Post-Rewind Tail Proofs (`Zlib.Proof.GzlibSeekTail`)
Proves `gzseek64_tail2_vc` and `gzseek64_tail4_vc` in an isolated module to keep RSS low. -/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzlib Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

private theorem readVal_ptr_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {inner : CTy} {v : Val}
    (hr : Sem.readVal tags m b off (.ptr inner) = some v) : v = .null ∨ ∃ pb po, v = .ptr pb po := by
  unfold Sem.readVal at hr; simp only [CTy.unqual, bind, Option.bind, pure, Pure.pure] at hr
  cases hb : m.blocks b with | none => simp [hb] at hr | some blk =>
  simp only [hb] at hr; cases hal : Mem.isAligned blk off 8 with | false => simp [hal, guard] at hr | true =>
  simp only [hal, guard, ↓reduceIte] at hr; cases hrb : m.readBytes b off 8 with | none => simp [hrb] at hr | some bs =>
  simp only [hrb] at hr
  cases hdp : Mem.decodePtr bs with
  | none => simp [hdp] at hr
  | some dp =>
    simp only [hdp] at hr
    cases dp with
    | null => cases hr; exact Or.inl rfl
    | ptr pb poff => cases hr; exact Or.inr ⟨pb, poff, rfl⟩
    | fnPtr _ => cases hr

private theorem vcBinary_u64_eq {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 64} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .eq (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u64 a) (.int .u64) (.int .u64 b) (.int .u64) K := by
  have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨trivial, hk⟩

private theorem vcCast_i64_to_u32 {m : Mem} {ty : CTy} (hty : ty.unqual = .int .u32 := by rfl) {v : BitVec 64}
    {K : Val → CTy → Prop} (hk : K (.int .u32 (BitVec.ofInt 32 v.toInt)) ty) : vcCast m ty (.int .i64 v) K :=
  vcCast_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte] using hk)

private theorem vcBinary_u32_sub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a - b)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 a) (.int .u32) (.int .u32 b) (.int .u32) K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) - BitVec.ofInt 32 (↑b.toNat) = a - b by simp) ▸ hk

theorem vcBinary_i64_sub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .i64 := by rfl) (ht2 : t2.intKind? = some .i64 := by rfl)
    {a b : BitVec 64} (hin : IntKind.i64.inRange (a.toInt - b.toInt) = true) {K : Val → CTy → Prop}
    (hk : K (.int .i64 (a - b)) (.int .i64)) : vcBinary cfg tags m .sub (.int .i64 a) t1 (.int .i64 b) t2 K :=
  vcBinary_i64_addsub (Or.inr rfl) ht1 ht2 (by simpa using hin) (by simpa using hk)

theorem vcBinary_i64_u32_sub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .i64 := by rfl) (ht2 : t2.intKind? = some .u32 := by rfl)
    {a : BitVec 64} {b : BitVec 32} (hin : IntKind.i64.inRange (a.toInt - (b.toNat : Int)) = true) {K : Val → CTy → Prop}
    (hk : K (.int .i64 (a - BitVec.ofInt 64 (b.toNat : Int))) (.int .i64)) :
    vcBinary cfg tags m .sub (.int .i64 a) t1 (.int .u32 b) t2 K :=
  vcBinary_i64_u32_addsub (Or.inr rfl) ht1 ht2 (by simpa using hin) (by simpa using hk)

theorem vcBindVal_i64 {bv : BitVec 64} {K : Val → Prop}
    (hk : ∀ bv' : BitVec 64, bv' = bv → K (.int .i64 bv')) : vcBindVal (.int .i64 bv) K := hk

theorem vcBindVal_u64 {bv : BitVec 64} {K : Val → Prop}
    (hk : ∀ bv' : BitVec 64, bv' = bv → K (.int .u64 bv')) : vcBindVal (.int .u64 bv) K := hk

theorem vcBindVal_i32 {bv : BitVec 32} {K : Val → Prop}
    (hk : ∀ bv' : BitVec 32, bv' = bv → K (.int .i32 bv')) : vcBindVal (.int .i32 bv) K := hk

theorem vcBindVal_u32 {bv : BitVec 32} {K : Val → Prop}
    (hk : ∀ bv' : BitVec 32, bv' = bv → K (.int .u32 bv')) : vcBindVal (.int .u32 bv) K := hk

theorem exitBlock_same_len {r : RegEnv} {m : Mem} {os : OSState} {n s0 : Nat}
    (hn : r.length = n := by rfl) (hs : s0 = 0 := by rfl) :
    ({ regs := r, stack := [], mem := m, os := os } : SymState).exitBlock n s0 =
      { regs := r, stack := [], mem := m, os := os } := by
  subst hn; subst hs; cases m; simp [SymState.exitBlock, Mem.freeStack]

private theorem vcExprR_sizeof_i32_eq_z_off64 {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    (hsz4 : sizeofTy prog.tags (.int .i32) = 4) (hsz8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .i32 0) (.int .i32) s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh
      (.binary .eq (.sizeOfTy (.int .i32)) (.sizeOfTy (.typedef "z_off64_t" (.int .i64)))) K := by
  unfold vcExprR; unfold vcExprR; rw [hsz4]; dsimp only; unfold vcExprR; rw [hsz8]; refine vcBinary_u64_eq ?_
  dsimp only [IntKind.bits]
  have hcmp : Sem.cmpOrd .eq ((4#64).toNat : Int) ((8#64).toNat : Int) = false := by decide
  simpa only [hcmp, Bool.false_eq_true, ↓reduceIte] using hk

private theorem vcBinary_ptr_add_zero_u32 {tags : TypeEnv} {m : Mem} {oldV : Val} {nBv : BitVec 32}
    (hn0 : nBv = 0) (hsh : oldV = .null ∨ ∃ pb po, oldV = .ptr pb po) {K : Val → CTy → Prop}
    (hk : K oldV (.ptr (.int .u8))) :
    vcBinary zlibPointerConfig tags m .add oldV (.ptr (.int .u8)) (.int .u32 nBv) (.int .u32) K := by
  subst hn0; rcases hsh with rfl | ⟨pb, po, rfl⟩ <;> exact hk

private theorem vcBinary_ptr_add_u8_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {xOff : Nat} {nBv : BitVec 32} {blk : Block}
    (hb : m.blocks b = some blk) (hle : xOff + nBv.toNat ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofNat (xOff + nBv.toNat))) (.ptr (.int .u8))) :
    vcBinary zlibPointerConfig tags m .add (.ptr b (Int64.ofNat xOff)) (.ptr (.int .u8)) (.int .u32 nBv) (.int .u32) K := by
  change match Option.map (·, CTy.ptr (.int .u8)) (Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b (Int64.ofNat xOff)) (.int .u8) ↑nBv.toNat) with
    | some (rv, rt) => K rv rt | none => False
  unfold Sem.evalPtrAdd
  by_cases hn0 : nBv.toNat = 0
  · have hz : ((↑(0 : Nat) : Int) == 0 && true) = true := rfl
    simpa only [zlibPointerConfig, hn0, hz, ↓reduceIte, Option.map, Nat.add_zero] using hk
  · have hnz : ((↑nBv.toNat : Int) == 0 && true) = false := by simp [beq_false_of_ne (by omega : (↑nBv.toNat : Int) ≠ 0)]
    have hxo : (Int64.ofNat xOff).toInt = (xOff : Int) := by
      have hlt := Nat.lt_of_le_of_lt (by omega : xOff ≤ blk.size) blk.sizeLt
      have hlim : ptrDiffLimit = 2 ^ 63 := rfl
      change (BitVec.ofNat 64 xOff).toInt = (xOff : Int)
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hsz1 : (max 1 (sizeofTy tags (.int .u8)) : Int) = 1 := by rw [sizeofTy_int]; decide
    have hg : (0 ≤ (xOff : Int) + ↑nBv.toNat && (xOff : Int) + ↑nBv.toNat ≤ ↑blk.size) = true := by simp; omega
    have hadd : Int64.ofInt ((xOff : Int) + ↑nBv.toNat) = Int64.ofNat (xOff + nBv.toNat) := by
      have hc : (xOff : Int) + ↑nBv.toNat = ↑(xOff + nBv.toNat) := by omega
      rw [hc]; exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
    simpa only [zlibPointerConfig, hnz, Bool.false_eq_true, ↓reduceIte, hb, hxo, hsz1, Int.mul_one,
      bind, Option.bind, guard, hg, pure, Pure.pure, Option.map, hadd] using hk

set_option hygiene false in
local macro "seek_omega" : tactic => `(tactic| (
  try clear hk; try clear J_n; try clear J_nx; try clear hreadK2
  try clear hsatA; try clear hsxA; try clear hsxK1; try clear hsxK2; try clear hsxK3
  try clear hmutK1; try clear hmutK2; try clear hmutK3; try clear heff0A; try clear heffK1; try clear heffK2; try clear heffK3
  try clear hinvA0; try clear hgzA_blk; try clear hsz0A; try clear hreadA; try clear hwriteA
  try clear hinv0; try clear hfresh; try clear hlibA; try clear heffA
  try clear hok_g; try clear hok_x; try clear h
  try dsimp only [IntKind.bits] at *
  omega))

noncomputable def gzseek64Specs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (SpecEnv.insert (gzlibLibcSpecEnv h userExt) (gz_errorCoreSpec h userExt).spec) (gzrewindSpec h userExt).spec

private def gzseek64Tail2 : List AnnStmt :=
  match annotateCStmt {} gzlibTU_fn_gzseek64.body with
  | .block ss => ss.drop 17
  | _ => []

def gzseek64Tail4 : List AnnStmt :=
  match annotateCStmt {} gzlibTU_fn_gzseek64.body with
  | .block ss => ss.drop 15
  | _ => []

def gzseek64Tail6 : List AnnStmt :=
  match annotateCStmt {} gzlibTU_fn_gzseek64.body with
  | .block ss => ss.drop 13
  | _ => []

def gzseek64CopyBody : AnnStmt :=
  match gzseek64Tail6 with
  | (.ifStmt _ t _) :: _ => t
  | _ => .nop

private def gzseek64SkipInv (prog : Prog) (mA : Mem) (osA : OSState)
    (gw gwA : GzWitness) (modeA : Int) (sizeA : Nat) (pos1 : BitVec 64) (wh0 : BitVec 32) (sK : SymState) : Prop :=
  sK.stack = [] ∧ sK.os = osA ∧
  ∃ (offK : BitVec 64) (nVal : Val) (xHaveK : Nat) (xPosK : Int),
    sK.regs = [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("pos", .int .i64 pos1, .typedef "z_off64_t" (.int .i64)),
      ("ret", .undef, .typedef "z_off64_t" (.int .i64)), ("n", nVal, .int .u32), ("whence", .int .i32 wh0, .int .i32),
      ("offset", .int .i64 offK, .typedef "z_off64_t" (.int .i64)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))] ∧
    OSLocalEffect mA sK.mem osA osA [(gw.gzBid, 0, 24)] (fun _ => False) (fun _ => False) (fun _ => False) ∧
    readNatField? prog.tags sK.mem (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHaveK ∧
    readIntField? prog.tags sK.mem (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPosK ∧
    0 ≤ offK.toInt ∧ xPosK + offK.toInt ≤ 2 ^ 63 - 1 ∧ 0 ≤ xPosK + (xHaveK : Int) ∧ xPosK + (xHaveK : Int) ≤ 2 ^ 63 - 1 ∧
    (modeA = 31153 → 0 ≤ xPosK ∧ xHaveK = 0 ∧ sK.mem = mA) ∧ (sizeA = 0 → xHaveK = 0) ∧
    (0 < sizeA ∧ modeA = 7247 → xHaveK ≤ 2 * sizeA ∧ (xHaveK = 0 ∨ ∀ outBid outBlk, gwA.out? = some outBid → mA.blocks outBid = some outBlk →
      ∃ xOff, readField? prog.tags sK.mem (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) ∧
        xOff + xHaveK ≤ 2 * sizeA ∧ ∀ j < xHaveK, ∃ u : UInt8, outBlk.bytes (xOff + j) = .byte u)) ∧
    (offK.toInt ≠ 0 → xHaveK = 0)

def gzseek64AfterRewindInv (prog : Prog) (gEnv : Env) (m0 m : Mem) (os0 os : OSState)
    (gw : GzWitness) (off0 pos0 pos1 : BitVec 64) (wh0 : BitVec 32) (sA : SymState) : Prop :=
  sA.stack = [] ∧ sA.os.strerrorBlk = os.strerrorBlk ∧
  ∃ (rew : Bool) (xHaveA : Nat) (xPosA : Int),
    let gwA : GzWitness := if rew then { gw with msg? := none } else gw
    sA.regs = RegEnv.set [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("pos", .int .i64 pos0, .typedef "z_off64_t" (.int .i64)),
      ("ret", .undef, .typedef "z_off64_t" (.int .i64)), ("n", .undef, .int .u32), ("whence", .int .i32 wh0, .int .i32),
      ("offset", .int .i64 off0, .typedef "z_off64_t" (.int .i64)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))] "pos" (.int .i64 pos1) (.typedef "z_off64_t" (.int .i64)) ∧
    GzStateInv prog.tags gEnv sA.mem gwA ∧ LibGlobalsOk prog gEnv m0 os0 sA.mem sA.os ∧
    OSLocalEffect m sA.mem os sA.os [] (fun b => rew = true ∧ b = gw.gzBid) (fun _ => False) (fun b => rew = true ∧ gw.msg? = some b) ∧
    readNatField? prog.tags sA.mem (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHaveA ∧
    readIntField? prog.tags sA.mem (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPosA ∧
    xPosA ≤ pos1.toInt ∧ pos1.toInt - xPosA ≤ 2 ^ 63 - 1 ∧
    (GzStrmMsgSafe prog.tags m os gw.gzBid → GzStrmMsgSafe prog.tags sA.mem sA.os gw.gzBid) ∧
    (GzRest prog.tags m gw.gzBid → GzRest prog.tags sA.mem gw.gzBid)

theorem gw_clear_msg_owned_sub {gw : GzWitness} {b : BlockId}
    (hb : b ∈ ({ gw with msg? := none } : GzWitness).ownedList) : b ∈ gw.ownedList := by
  simp only [GzWitness.ownedList, Option.toList_none, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb ⊢
  rcases hb with (((h1 | h2) | hin) | hout) | hst
  · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h2))))
  · exact Or.inl (Or.inl (Or.inr hin))
  · exact Or.inl (Or.inr hout)
  · exact Or.inr hst

private theorem gzseek64_tail2_vc {prog : Prog} {gEnv : Env} {m0 m mA : Mem} {os0 os osA : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {gw : GzWitness} {rew : Bool} {modeA : Int} {sizeA : Nat} {off0 pos1 : BitVec 64} {wh0 : BitVec 32} {k : ContPost}
    (hinv0 : GzStateInv prog.tags gEnv m gw) (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hgz_ne_errA : gw.gzBid ≠ osA.errnoBlk) (hstrA : osA.strerrorBlk = os.strerrorBlk)
    (hinvA0 : GzStateInv prog.tags gEnv mA (if rew then { gw with msg? := none } else gw))
    (hlibA : LibGlobalsOk prog gEnv m0 os0 mA osA)
    (heffA : OSLocalEffect m mA os osA [] (fun b => rew = true ∧ b = gw.gzBid) (fun _ => False) (fun b => rew = true ∧ gw.msg? = some b))
    (hsafeA : (GzStrmMsgSafe prog.tags m os gw.gzBid → GzStrmMsgSafe prog.tags mA osA gw.gzBid) ∧
      (GzRest prog.tags m gw.gzBid → GzRest prog.tags mA gw.gzBid))
    (hmA : readIntField? prog.tags mA (.ptr gw.gzBid 0) "gz_state" "mode" = some modeA)
    (hszA : readNatField? prog.tags mA (.ptr gw.gzBid 0) "gz_state" "size" = some sizeA)
    (hk : k.onReturn = (fnEntryPost gzlibTU_fn_gzseek64 (GzFileMutPost prog gEnv (fun v => ∃ r : BitVec 64, v = .int .i64 r)) m os [.ptr gw.gzBid 0, .int .i64 off0, .int .i32 wh0]).onReturn)
    (sK : SymState) (hJK : gzseek64SkipInv prog mA osA gw (if rew then { gw with msg? := none } else gw) modeA sizeA pos1 wh0 sK) :
    vcStmtListGen true prog zlibPointerConfig (gzseek64Specs h userExt).toContracts prog.globalEnv
      (.typedef "z_off64_t" (.int .i64)) k sK gzseek64Tail2 := by
  dsimp only [gzseek64Tail2, gzlibTU_fn_gzseek64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.reverse, List.reverseAux, List.drop]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hnd := hinv0.1
  let gwA : GzWitness := if rew then { gw with msg? := none } else gw
  have hgwA_bid : (if rew then { gw with msg? := none } else gw).gzBid = gw.gzBid := by cases rew <;> rfl
  have hgwA_fresh : HeapBlocksFreshFromLib m0 os0 gwA.ownedList := fun b hb => hfresh b (by
    cases rew
    · exact hb
    · exact gw_clear_msg_owned_sub hb)
  have hinvA_copy : GzStateInv prog.tags gEnv mA gwA := hinvA0
  rcases hinvA_copy with ⟨_, hgzA_blk, ⟨_, _, _, hpathA_f⟩, _, _, _, _, wantA, _, _, pastA, _, _, _, errA, _, _,
    f1A, _, f3A, f4A, _, _, f7A, _, _, _, f11A, _, _, _, b2A, b3A, b4A, b5A, _, _, _, _, _, hmrA, _, hsz0A, _, _⟩
  rw [hgwA_bid] at hgzA_blk hpathA_f f1A f3A f4A f7A f11A
  obtain ⟨gzBlkA, hgbA, hgkA, hgpA, hgsA, hgaA⟩ := hgzA_blk
  rw [hmA] at f1A; cases f1A; rw [hszA] at f3A; cases f3A
  rcases sK with ⟨rK, stkK, mK, osK⟩
  rcases hJK with ⟨hstkK, hosK, offK, _, xHaveK, xPosK, hregsK, heffK, hhaveK, hposK, hoffK0, hxpk_sk, hxpk_lo, hxpk_hi, hwk, hsz0k, hreadk, hskh⟩
  dsimp only at hstkK hosK hregsK heffK hhaveK hposK; subst stkK; subst osK; subst rK
  have hgz_blkK : HeapRwBlock mK gw.gzBid 248 8 := by
    by_cases htb : TouchesBlock [(gw.gzBid, 0, 24)] gw.gzBid
    · obtain ⟨blkK, hbK, hmK, _⟩ := heffK.2.2.2.2.2.1 gw.gzBid gzBlkA hgbA hgz_ne_errA (Or.inl htb) id (fun _ => rfl)
      exact ⟨blkK, hbK, hmK.2.2.2.1.trans hgkA, hmK.2.2.1.trans hgpA, hmK.1.symm ▸ hgsA, hmK.2.1.symm ▸ hgaA⟩
    · exact ⟨gzBlkA, (heffK.2.2.2.2.1 gw.gzBid (Option.isSome_iff_exists.mpr ⟨gzBlkA, hgbA⟩) htb id id hgz_ne_errA (fun _ => rfl)).trans hgbA, hgkA, hgpA, hgsA, hgaA⟩
  have hpathK : readField? prog.tags mK (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
    have hpw : (if rew then { gw with msg? := none } else gw).pathBid = gw.pathBid := by cases rew <;> rfl
    rw [readField?_gz_of_osLocalEffect h heffK hgbA hgz_ne_errA id (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "path" = some _) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide), ← hpw]; exact hpathA_f
  have hsatK := gzState_to_structAt_empty h hgz_blkK hpathK
  rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; gz_write_discard h, hsatK, "skip"; apply vcCast_i64 rfl; refine ⟨vst_int _, fun mFin _ hsatFin hmutFin => ?_⟩
  let mrSk : List (BlockId × Nat × Nat) := if modeA = 31153 then [(gw.gzBid, 112, 120)] else [(gw.gzBid, 0, 24), (gw.gzBid, 112, 120)]
  have hmrSk_mem : ∀ r ∈ mrSk, r = (gw.gzBid, 0, 24) ∨ r = (gw.gzBid, 112, 120) := by
    intro r hr; by_cases hmw_c : modeA = 31153 <;> simp only [mrSk, hmw_c, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    · exact Or.inr hr
    · exact hr
  have heffA_Fin : OSLocalEffect mA mFin osA osA mrSk (fun _ => False) (fun _ => False) (fun _ => False) := by
    by_cases hmw_c : modeA = 31153
    · simp only [mrSk, hmw_c, ↓reduceIte]
      have hmeq : mK = mA := (hwk hmw_c).2.2
      have hmutFinA : MemMutRange mA mFin gw.gzBid _ _ := hmeq ▸ hmutFin
      exact OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr mA osA [(gw.gzBid, 112, 120)])
        hmutFinA (Option.isSome_iff_exists.mpr ⟨gzBlkA, hgbA⟩) (.head _) (by change 112 ≤ 0 + 112; omega) (by change 0 + 112 + 8 ≤ 120; omega)
    · simp only [mrSk, hmw_c, ↓reduceIte]
      exact OSLocalEffect.step_range_mem (heffK.mono (fun _ _ ⟨r, hr, hrb, h1, h2⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨(gw.gzBid, 0, 24), .head _, hrb, h1, h2⟩)
        (fun _ ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨(gw.gzBid, 0, 24), .head _, hrb⟩) (fun _ hc => hc) (fun _ hc => hc))
        hmutFin (Option.isSome_iff_exists.mpr hsatK.blk_some) (.tail _ (.head _)) (by change 112 ≤ 0 + 112; omega) (by change 0 + 112 + 8 ≤ 120; omega)
  rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, vcReturn_i64 rfl ?_⟩; dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
  have hgz_invFin : GzStateInv prog.tags gEnv mFin gwA := by
    let gwA' : GzWitness := { gw with msg? := if rew then none else gw.msg? }
    have hgwA'_eq : gwA = gwA' := by dsimp only [gwA, gwA']; cases rew <;> cases gw <;> rfl
    have hinvA0' : GzStateInv prog.tags gEnv mA gwA' := hgwA'_eq ▸ hinvA0
    have hgwA'_fresh : HeapBlocksFreshFromLib m0 os0 gwA'.ownedList := hgwA'_eq ▸ hgwA_fresh
    have hgwA'_out : gwA.out? = gwA'.out? := by rw [hgwA'_eq]
    have hgwA'_msg : gwA'.msg?.isSome = true → errA ≠ -4 := by rw [← hgwA'_eq]; exact b2A.1
    have hsame : (if false then { gwA' with msg? := none } else gwA') = gwA := hgwA'_eq.symm
    rw [← hsame]
    have hdisj : ∀ r ∈ mrSk, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧ (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by intro r hr; rcases hmrSk_mem r hr with rfl | rfl <;> (dsimp only; decide)
    have hprF := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd) (hd : ∀ r ∈ mrSk, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) => readField?_gz_of_osLocalEffect h heffA_Fin hgbA hgz_ne_errA id (fun _ => rfl) hf (fun r hr _ => hd r hr)
    have hhaveF : readNatField? prog.tags mFin (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHaveK := by
      unfold readNatField? readField? at hhaveK ⊢; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← h.base.prog_tags_eq] at hhaveK ⊢
      simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hhaveK ⊢; have h0e : Int64.ofInt ((0 : Nat) : Int) = (0 : Int64) := rfl; rw [h0e] at hhaveK ⊢
      rw [readVal_eq_of_memMutRange hmutFin hsatK.blk_some.choose_spec hgz_ne_errA (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 0 + 112; omega))]; exact hhaveK
    have hposF : readIntField? prog.tags mFin (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPosK := by
      unfold readIntField? readField? at hposK ⊢; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_pos, ← h.base.prog_tags_eq] at hposK ⊢
      simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hposK ⊢
      rw [readVal_eq_of_memMutRange hmutFin hsatK.blk_some.choose_spec hgz_ne_errA (by decide) (Or.inr (by rw [sizeofTy_typedef, sizeofTy_int]; change 16 + 8 ≤ 0 + 112; omega))]; exact hposK
    exact gzStateInv_of_gz_mut (gw := gwA') (herr_rng' := b2A.2) (clearMsg := false) (wantN := wantA) (past' := pastA) (skip' := offK.toInt) (err' := errA) (xHaveN := xHaveK) (xPos' := xPosK)
      h hlibA hinvA0' hgwA'_fresh (heffA_Fin.congr_freed fun _ => by simp) rfl (fun r hr => by rcases hmrSk_mem r hr with rfl | rfl <;> rfl) hdisj
      (by unfold readNatField?; rw [hprF "want" _ (by gz_schema_field_tac) (fun r hr => by rcases hmrSk_mem r hr with rfl | rfl <;> (dsimp only; decide))]; exact f4A)
      (by unfold readIntField?; rw [hprF "past" _ (by gz_schema_field_tac) (fun r hr => by rcases hmrSk_mem r hr with rfl | rfl <;> (dsimp only; decide))]; exact f7A)
      (hsatFin.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl)
      (by unfold readIntField?; rw [hprF "err" _ (by gz_schema_field_tac) (fun r hr => by rcases hmrSk_mem r hr with rfl | rfl <;> (dsimp only; decide))]; exact f11A)
      hhaveF hposF
      (fun hmr_eq => by rw [hmA] at hmr_eq; cases hmr_eq; obtain ⟨_, _, _, eofA, _, _, _, heA, _⟩ := hmrA rfl; rw [hgwA_bid] at heA; exact ⟨eofA, by unfold readIntField?; rw [hprF "eof" _ (by gz_schema_field_tac) (fun r hr => by rcases hmrSk_mem r hr with rfl | rfl <;> (dsimp only; decide))]; exact heA, Or.inr heA⟩)
      ⟨fun r hr => by rcases hmrSk_mem r hr with rfl | rfl <;> (dsimp only; decide), hgwA'_msg⟩
      b3A b4A (fun sz0 hs0 => by rw [hszA] at hs0; cases hs0; exact b5A) ⟨hoffK0, hxpk_sk, hxpk_lo, hxpk_hi, fun hmw => by rw [hmA] at hmw; cases hmw; exact (hwk rfl).1⟩
      (fun hs0 => by rw [hszA] at hs0; cases hs0; have hav0A := (hsz0A rfl).2.2.2.2.2.1; rw [hgwA_bid] at hav0A; exact ⟨hsz0k rfl, by unfold readNatField?; rw [readField?_strm_of_osLocalEffect h heffA_Fin hgbA hgz_ne_errA id (fun _ => rfl) (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (fun r hr _ => by rcases hmrSk_mem r hr with rfl | rfl <;> (dsimp only; decide))]; exact hav0A⟩)
      (fun sz0 hs0 hpos hmr0 => by
        rw [hszA] at hs0; cases hs0; rw [hmA] at hmr0; cases hmr0
        obtain ⟨hle2, hnx⟩ := hreadk ⟨hpos, rfl⟩
        exact ⟨Or.inl (fun r hr => by rcases hmrSk_mem r hr with rfl | rfl <;> (dsimp only; decide)), hle2,
          hnx.imp id fun hx ob oblk hob hoblk => let ⟨xo, hxf, h1, h2⟩ := hx ob oblk (hgwA'_out.trans hob) hoblk
            ⟨xo, by unfold readField? at hxf ⊢; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_next, ← h.base.prog_tags_eq] at hxf ⊢; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hxf ⊢
                    rw [readVal_eq_of_memMutRange hmutFin hsatK.blk_some.choose_spec hgz_ne_errA (by decide) (Or.inr (by rw [sizeofTy_ptr]; change 8 + 8 ≤ 0 + 112; omega))]; exact hxf, h1, h2⟩⟩)
      (fun sz0 hs0 _ hmw1 => by
        rw [hszA] at hs0; cases hs0; rw [hmA] at hmw1; cases hmw1
        exact ⟨(hwk rfl).2.1, fun r hr => by simp only [mrSk, ↓reduceIte, List.mem_singleton] at hr; subst hr; dsimp only; decide,
          fun r hr => by simp only [mrSk, ↓reduceIte, List.mem_singleton] at hr; subst hr; dsimp only; decide⟩)
  have heff_blkFin : OSLocalEffect m mFin os osA [] (fun b => b = gw.gzBid) (fun _ => False) (fun b => rew = true ∧ gw.msg? = some b) := by
    have hstep2 := OSLocalEffect.ranges_to_block1 (fun r hr => by rcases hmrSk_mem r hr with rfl | rfl <;> rfl) heffA_Fin
    exact ((heffA.trans hstep2).congr_freed fun _ => by simp).mono (fun _ _ ⟨_, hc, _⟩ => by cases hc) (fun _ ⟨_, hc, _⟩ => by cases hc)
      (fun b hb => hb.elim And.right fun h2 => h2.elim id fun ⟨_, hc⟩ => False.elim hc) (fun _ ha => ha.elim And.left id)
  refine ⟨⟨pos1, rfl⟩, hstrA, Or.inr ⟨gw.gzBid, rew, fun b => rew = true ∧ gw.msg? = some b, rfl, heff_blkFin, fun gw2 hbid2 hinv2 => ?_⟩⟩
  cases gzWitness_eq_of_inv hbid2.symm hinv0 hinv2
  exact ⟨hgz_invFin, fun b => by
    cases rew
    · simp
    · simpa using gz_msg_eq_iff_dropped hnd b,
    ⟨fun hs => gzStrmMsgSafe_of_osLocalEffect h heffA_Fin hgbA hgz_ne_errA id rfl
      (fun r hr _ => by rcases hmrSk_mem r hr with rfl | rfl <;> (dsimp only; omega)) (hsafeA.1 hs),
     fun hr => ⟨gzWriteRest_of_osLocalEffect h heffA_Fin hgbA hgz_ne_errA id rfl
      (fun r hr _ => by rcases hmrSk_mem r hr with rfl | rfl <;> (dsimp only; omega)) (hsafeA.2 hr).1,
      GzReadRest.of_vals (hsatFin.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl) (by
        unfold readNatField? readField? at hhaveK ⊢; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← h.base.prog_tags_eq] at hhaveK ⊢
        simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hhaveK ⊢; have h0e : Int64.ofInt ((0 : Nat) : Int) = (0 : Int64) := rfl; rw [h0e] at hhaveK ⊢
        rw [readVal_eq_of_memMutRange hmutFin hsatK.blk_some.choose_spec hgz_ne_errA (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 0 + 112; omega))]; exact hhaveK) hskh⟩⟩⟩

theorem gzseek64_tail4_vc {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {gw : GzWitness} {off0 pos0 pos1 : BitVec 64} {wh0 : BitVec 32} {k : ContPost}
    (hinv0 : GzStateInv prog.tags gEnv m gw) (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hgz_ne_err : gw.gzBid ≠ os.errnoBlk) (hpos1_hi : pos1.toInt ≤ 2 ^ 63 - 1)
    (hk : k.onReturn = (fnEntryPost gzlibTU_fn_gzseek64 (GzFileMutPost prog gEnv (fun v => ∃ r : BitVec 64, v = .int .i64 r)) m os [.ptr gw.gzBid 0, .int .i64 off0, .int .i32 wh0]).onReturn)
    (sA : SymState) (hJA : gzseek64AfterRewindInv prog gEnv m0 m os0 os gw off0 pos0 pos1 wh0 sA) :
    vcStmtListGen true prog zlibPointerConfig (gzseek64Specs h userExt).toContracts prog.globalEnv
      (.typedef "z_off64_t" (.int .i64)) k sA gzseek64Tail4 := by
  dsimp only [gzseek64Tail4, gzlibTU_fn_gzseek64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.reverse, List.reverseAux, List.drop]
  have hok_g := gzStateLayoutOK_of_init h; have hok_x := gzFileLayoutOK_of_init h
  rcases sA with ⟨rA, stkA, mA, osA⟩
  rcases hJA with ⟨hstkA, hstrA, rew, xHaveA, xPosA, hregsA, hinvA, hlibA, heffA, hhaveA, hposA, hle_xpA, hdiffA_hi, hsafeA⟩
  dsimp only at hstkA hstrA hregsA hinvA hlibA heffA hhaveA hposA hsafeA; subst stkA; subst rA
  have hgz_ne_errA : gw.gzBid ≠ osA.errnoBlk := by rw [heffA.2.1]; exact hgz_ne_err
  let gwA : GzWitness := if rew then { gw with msg? := none } else gw
  have hgwA_bid : (if rew then { gw with msg? := none } else gw).gzBid = gw.gzBid := by cases rew <;> rfl
  have hinvA0 : GzStateInv prog.tags gEnv mA gwA := hinvA
  rcases hinvA with ⟨-, hgzA_blk, ⟨_, -, -, hpathA_f⟩, -, modeA, _, sizeA, _, _, _, _, _, _, _, _, _, _,
    f1A, -, f3A, -, -, -, -, -, -, -, -, f12A, f13A, b1A, -, -, -, -, -, -, b8A, b9A, b10A, -, -, hsz0A, hreadA, hwriteA⟩
  rw [hgwA_bid] at hgzA_blk hpathA_f f1A f3A f12A f13A
  rw [hhaveA] at f12A; cases f12A; rw [hposA] at f13A; cases f13A
  change xPosA + (xHaveA : Int) ≤ 2 ^ 63 - 1 at b9A
  have hsatA : StructAt prog.tags mA gw.gzBid 0 gzStateSchema true (FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 modeA))) :=
    (gzState_to_structAt_empty h hgzA_blk hpathA_f).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1A).2.2
  have hsxA : StructAt prog.tags mA gw.gzBid 0 gzFileSchema true ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 xHaveA))).set "pos" (.int .i64 (BitVec.ofInt 64 xPosA))) :=
    ((by simpa using gzState_x_member hsatA hok_x : StructAt prog.tags mA gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hhaveA).2).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hposA).2.2
  obtain ⟨hxpA_lo, hxpA_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hposA
  have hpiA : (BitVec.ofInt 64 xPosA).toInt = xPosA := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
  have hxhA_lt : xHaveA < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl hhaveA
  have hmiA : (BitVec.ofInt 32 modeA).toInt = modeA := by rcases b1A with rfl | rfl <;> decide
  -- `offset = pos - state->x.pos;`
  rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsxA (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  refine vcBinary_i64_sub rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; rw [hpiA]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; seek_omega) ?_
  dsimp only [RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨by decide, rfl, rfl, vcCast_i64 rfl ⟨vst_int _, vcBindVal_i64 fun off2 hoff2 => ?_⟩⟩
  have hoff2_i : off2.toInt = pos1.toInt - xPosA := by
    rw [hoff2, BitVec.toInt_sub, hpiA]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  -- `if (state->mode == GZ_READ) { n = ...; x.have -= n; x.next += n; x.pos += n; offset -= n; }`
  refine vcStmtListGen_split1 (gzseek64SkipInv prog mA osA gw gwA modeA sizeA pos1 wh0) (by intro _; rfl) (by intro _; rfl) ?_ ?_
  · unfold vcStmtGen; unfold vcExprR; gz_read h, hsatA, "mode"; unfold vcExprR; refine vcBinary_i32_eq ?_
    rw [hmiA, show (BitVec.ofInt 32 7247).toInt = 7247 by decide]
    rcases b1A with rfl | rfl
    · simp only [decide_true, ↓reduceIte]; apply vcBranch_int_ne_zero (by decide)
      unfold vcStmtGen
      let J_n : SymState → Prop := fun sN => ∃ nBv : BitVec 32, nBv.toNat ≤ xHaveA ∧ (nBv.toNat : Int) ≤ off2.toInt ∧
        ((nBv.toNat : Int) = off2.toInt ∨ nBv.toNat = xHaveA) ∧ sN = { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("pos", .int .i64 pos1, .typedef "z_off64_t" (.int .i64)),
          ("ret", .undef, .typedef "z_off64_t" (.int .i64)), ("n", .int .u32 nBv, .int .u32), ("whence", .int .i32 wh0, .int .i32),
          ("offset", .int .i64 off2, .typedef "z_off64_t" (.int .i64)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))], stack := [], mem := mA, os := osA }
      refine vcStmtListGen_split1 J_n (by intro _; rfl) (by intro _; rfl) ?_ ?_
      · unfold vcStmtGen; unfold vcExprDiscard; dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
        unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR
        have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
        have hsz8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by rw [sizeofTy_typedef, sizeofTy_int]; rfl
        refine vcExprR_sizeof_i32_eq_z_off64 hsz4 hsz8 ?_
        apply vcBranch_int_eq_zero rfl; apply vcBranch_int_eq_zero rfl
        unfold vcExprR; unfold vcExprR; refine vcExprR_member_arrow_gzFile h rfl (by decide) hsxA (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        apply vcCast_u32_to_i64 rfl
        unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
        have hxhA_i : (BitVec.ofInt 64 (BitVec.ofNat 32 xHaveA).toNat).toInt = (xHaveA : Int) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxhA_lt, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
        refine vcBinary_i64_cmp (b := off2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl rfl ?_; rw [hxhA_i]
        by_cases hgt : off2.toInt < (xHaveA : Int)
        · have hcmp_t : Sem.cmpOrd .gt (xHaveA : Int) off2.toInt = true := decide_eq_true hgt
          simp only [hcmp_t, ↓reduceIte]
          apply vcBranch_int_ne_zero (by decide); apply vcBranch_int_ne_zero (by decide)
          unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
          apply vcCast_i64_to_u32 rfl
          dsimp only [RegEnv.lookup, RegEnv.set, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
          refine ⟨by decide, rfl, rfl, vcCast_u32 ⟨vst_int _, vcBindVal_u32 fun v hv => by
            have hn_nat : v.toNat = off2.toInt.toNat := by
              rw [hv, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by seek_omega) (by seek_omega)]
            exact ⟨v, by seek_omega, by seek_omega, by first | exact Or.inr hn_nat | exact Or.inl (by seek_omega), rfl⟩⟩⟩
        · have hcmp_f : Sem.cmpOrd .gt (xHaveA : Int) off2.toInt = false := decide_eq_false hgt
          simp only [hcmp_f, Bool.false_eq_true, ↓reduceIte]
          apply vcBranch_int_eq_zero rfl; apply vcBranch_int_eq_zero rfl
          refine vcExprR_member_arrow_gzFile h rfl (by decide) hsxA (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
          dsimp only [RegEnv.lookup, RegEnv.set, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
          refine ⟨by decide, rfl, rfl, vcCast_u32 ⟨vst_int _, vcBindVal_u32 fun v hv => by
            have hn_nat : v.toNat = xHaveA := by rw [hv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hxhA_lt
            exact ⟨v, by seek_omega, by seek_omega, by first | exact Or.inr hn_nat | exact Or.inl (by seek_omega), rfl⟩⟩⟩
      · rintro _ ⟨nBv, hn_le_xh, hn_le_off, hn_or, rfl⟩
        have heff0A : OSLocalEffect mA mA osA osA [(gw.gzBid, 0, 24)] (fun _ => False) (fun _ => False) (fun _ => False) :=
          OSLocalEffect.refl_mr mA osA _
        -- `state->x.have -= n;`
        rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide) (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) ?_
        unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
        refine StructAt.vc_compound_write_match_by_mem rfl hsxA (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)).1 rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
        refine vcBinary_u32_sub (vcCast_u32 ⟨vst_int _, fun mK1 _ hsxK1_raw hmutK1 => ?_⟩)
        have hsub_u : BitVec.ofNat 32 xHaveA - nBv = BitVec.ofNat 32 (xHaveA - nBv.toNat) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxhA_lt, Nat.mod_eq_of_lt (by omega : xHaveA - nBv.toNat < 2 ^ 32)]
          omega
        have hsxK1 : StructAt prog.tags mK1 gw.gzBid 0 gzFileSchema true ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 (xHaveA - nBv.toNat)))).set "pos" (.int .i64 (BitVec.ofInt 64 xPosA))) := by
          rw [hsub_u] at hsxK1_raw; exact hsxK1_raw.sub_vals (by gz_sub_vals_tac)
        clear hsxK1_raw
        have heffK1 := OSLocalEffect.step_range_in heff0A hmutK1 (Option.isSome_iff_exists.mpr hsxA.blk_some) (by change 0 ≤ 0 + 0; omega) (by change 0 + 0 + 4 ≤ 24; omega)
        -- `state->x.next += n;`
        let J_nx : SymState → Prop := fun sN2 => sN2.stack = [] ∧ sN2.os = osA ∧
          sN2.regs = [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("pos", .int .i64 pos1, .typedef "z_off64_t" (.int .i64)),
            ("ret", .undef, .typedef "z_off64_t" (.int .i64)), ("n", .int .u32 nBv, .int .u32), ("whence", .int .i32 wh0, .int .i32),
            ("offset", .int .i64 off2, .typedef "z_off64_t" (.int .i64)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))] ∧
          OSLocalEffect mA sN2.mem osA osA [(gw.gzBid, 0, 24)] (fun _ => False) (fun _ => False) (fun _ => False) ∧
          StructAt prog.tags sN2.mem gw.gzBid 0 gzFileSchema true ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 (xHaveA - nBv.toNat)))).set "pos" (.int .i64 (BitVec.ofInt 64 xPosA))) ∧
          (0 < sizeA → xHaveA - nBv.toNat ≤ 2 * sizeA ∧ (xHaveA - nBv.toNat = 0 ∨ ∀ outBid outBlk, gwA.out? = some outBid → mA.blocks outBid = some outBlk →
            ∃ xOff, readField? prog.tags sN2.mem (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBid (Int64.ofNat xOff)) ∧
              xOff + (xHaveA - nBv.toNat) ≤ 2 * sizeA ∧ ∀ j < xHaveA - nBv.toNat, ∃ u : UInt8, outBlk.bytes (xOff + j) = .byte u))
        refine vcStmtListGen_split1 J_nx (by intro _; rfl) (by intro _; rfl) ?_ ?_
        · unfold vcStmtGen; refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide) (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) ?_
          unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
          unfold vcAssignPlaceFinish; refine ⟨hsxK1.blk_some, (fun _ hp => by cases hp), ?_⟩; dsimp only [Sem.assignOpToBin?]
          rcases Nat.eq_zero_or_pos xHaveA with hx0 | hxpos
          · have hn0 : nBv = 0 := by apply BitVec.eq_of_toNat_eq; have hz0 : (0 : BitVec 32).toNat = 0 := rfl; rw [hz0]; omega
            cases hrv_nx : Sem.readVal prog.tags mK1 gw.gzBid (Int64.ofInt ((0 : Int64).toInt + (8 : Nat))) (.ptr (.int .u8)) with
            | none =>
              obtain ⟨blk1, hb1, hrw1, hinb1, hal1⟩ := hsxK1.cell
              refine ⟨rfl, Or.inl rfl, rfl, rfl, ⟨.u32, by rw [hn0]; rfl⟩,
                ⟨blk1, hb1, hrw1 rfl,
                  by rw [sizeofTy_ptr]; have := (inBounds_iff.mp hinb1).2; exact inBounds_iff.mpr ⟨by decide, by dsimp only [gzFileSchema] at this; change 8 + 8 ≤ blk1.size; omega⟩,
                  by rw [alignofTy_ptr]; dsimp only [gzFileSchema] at hal1; unfold Mem.isAligned at hal1 ⊢
                     have h8 : (Int64.ofInt (Int64.toInt 0 + (8 : Nat))).toInt = 8 := rfl
                     rw [h8]; simp only [Int64.toInt_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
                     exact ⟨⟨by omega, by omega⟩, by omega⟩⟩,
                rfl, rfl, rfl, heffK1, hsxK1, fun _ => ⟨by omega, Or.inl (by omega)⟩⟩
            | some oldV =>
              have hsh := readVal_ptr_shape hrv_nx
              refine vcBinary_ptr_add_zero_u32 hn0 hsh ?_
              rcases hsh with rfl | ⟨pb, po, rfl⟩
              · apply vcCast_ptr_null; refine ⟨vst_null, ?_⟩
                obtain ⟨mK2, hwrK2, hsxK2, hmutK2⟩ := hsxK1.writeField_some (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) (v := .null) (vst_null (ty := .ptr (.int .u8)))
                rw [hwrK2]; exact ⟨rfl, rfl, rfl, OSLocalEffect.step_range_in heffK1 hmutK2 (Option.isSome_iff_exists.mpr hsxK1.blk_some) (by change 0 ≤ 0 + 8; omega) (by change 0 + 8 + 8 ≤ 24; omega),
                  hsxK2.sub_vals (by gz_sub_vals_tac), fun _ => ⟨by omega, Or.inl (by omega)⟩⟩
              · apply vcCast_ptr_ptr; refine ⟨vst_ptr _ _, ?_⟩
                obtain ⟨mK2, hwrK2, hsxK2, hmutK2⟩ := hsxK1.writeField_some (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) (v := .ptr pb po) (vst_ptr (ty := .ptr (.int .u8)) pb po)
                rw [hwrK2]; exact ⟨rfl, rfl, rfl, OSLocalEffect.step_range_in heffK1 hmutK2 (Option.isSome_iff_exists.mpr hsxK1.blk_some) (by change 0 ≤ 0 + 8; omega) (by change 0 + 8 + 8 ≤ 24; omega),
                  hsxK2.sub_vals (by gz_sub_vals_tac), fun _ => ⟨by omega, Or.inl (by omega)⟩⟩
          · have hsz_pos : 0 < sizeA := by rcases Nat.eq_zero_or_pos sizeA with h0 | hp; have := (hsz0A h0).2.2.2.1; omega; exact hp
            obtain ⟨_, _, outBidA, _, _, outBlkA, _, houtwA, _, _, _, _, _, _, _, hout_mA, _, _, hout_szA, _, _, _, _, _, _, _, hrxA⟩ := hreadA ⟨hsz_pos, rfl⟩
            obtain ⟨hxhA_le2s, hxn_or⟩ := hrxA rfl
            rcases hxn_or with hz | ⟨xOffA, hxnA, hxoff_le, hbytesA⟩; omega
            rw [hgwA_bid] at hxnA
            have hxnA_1 : readField? prog.tags mK1 (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr outBidA (Int64.ofNat xOffA)) := by
              unfold readField? at hxnA ⊢; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_next, ← h.base.prog_tags_eq] at hxnA ⊢
              simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hxnA ⊢
              rw [readVal_eq_of_memMutRange hmutK1 hsxA.blk_some.choose_spec hgz_ne_errA (by decide) (Or.inl (by change 0 + 0 + 4 ≤ 8; omega))]; exact hxnA
            have hrv_nx : Sem.readVal prog.tags mK1 gw.gzBid (Int64.ofInt ((0 : Int64).toInt + (8 : Nat))) (.ptr (.int .u8)) = some (.ptr outBidA (Int64.ofNat xOffA)) :=
              readVal_of_readField?_schema hok_x rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) hxnA_1
            have hout_ne_gz : outBidA ≠ gw.gzBid := by
              have h1 := (List.nodup_cons.mp hinvA0.1).1
              rw [hgwA_bid] at h1
              intro heq; subst heq
              exact h1 (List.mem_append_left _ (List.mem_append_right _ (by change gw.gzBid ∈ gwA.out?.toList; rw [houtwA]; exact List.Mem.head [])))
            have hout_m1 : mK1.blocks outBidA = some outBlkA := (hmutK1.2.1 outBidA hout_ne_gz).trans hout_mA
            rw [hrv_nx]; refine vcBinary_ptr_add_u8_u32 hout_m1 (by omega) ?_
            apply vcCast_ptr_ptr; refine ⟨vst_ptr _ _, ?_⟩
            obtain ⟨mK2, hwrK2, hsxK2, hmutK2⟩ := hsxK1.writeField_some (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) (v := .ptr outBidA (Int64.ofNat (xOffA + nBv.toNat))) (vst_ptr (ty := .ptr (.int .u8)) _ _)
            rw [hwrK2]; refine ⟨rfl, rfl, rfl, OSLocalEffect.step_range_in heffK1 hmutK2 (Option.isSome_iff_exists.mpr hsxK1.blk_some) (by change 0 ≤ 0 + 8; omega) (by change 0 + 8 + 8 ≤ 24; omega),
              hsxK2.sub_vals (by gz_sub_vals_tac), fun _ => ⟨by omega, Or.inr fun ob oblk hob hoblk => ?_⟩⟩
            rw [houtwA] at hob; cases hob; rw [hout_mA] at hoblk; cases hoblk
            exact ⟨xOffA + nBv.toNat, hsxK2.readField?_eq rfl (by gz_schema_field_tac) (by vc_field_vals_tac), by omega, fun j hj => by simpa [Nat.add_assoc] using hbytesA (nBv.toNat + j) (by omega)⟩
        · -- `state->x.pos += n; offset -= n;`
          rintro ⟨rK2, stkK2, mK2, osK2⟩ ⟨hstk2, hos2, hregs2, heffK2, hsxK2, hreadK2⟩
          dsimp only at hstk2 hos2 hregs2 heffK2 hsxK2 hreadK2; subst stkK2; subst osK2; subst rK2
          rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide) (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) ?_
          unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
          refine StructAt.vc_compound_write_match_by_mem rfl hsxK2 (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)).1 rfl rfl (by decide) (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
          have hn64_i : (BitVec.ofInt 64 (↑nBv.toNat : Int)).toInt = (nBv.toNat : Int) := by
            rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by have := nBv.isLt; seek_omega) (by have := nBv.isLt; seek_omega)
          refine vcBinary_i64_u32_addsub (Or.inl rfl) rfl rfl (by rw [hpiA]; unfold IntKind.inRange IntKind.minVal IntKind.maxVal; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; have := nBv.isLt; seek_omega) ?_
          simp only [↓reduceIte]; refine vcCast_i64 rfl ⟨vst_int _, fun mK3 _ hsxK3 hmutK3 => ?_⟩
          let xPosK_bv : BitVec 64 := BitVec.ofInt 64 xPosA + BitVec.ofInt 64 (↑nBv.toNat)
          have hxpk_i : xPosK_bv.toInt = xPosA + (nBv.toNat : Int) := by
            dsimp only [xPosK_bv]; rw [BitVec.toInt_add, hpiA, hn64_i]
            exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
          have heffK3 := OSLocalEffect.step_range_in heffK2 hmutK3 (Option.isSome_iff_exists.mpr hsxK2.blk_some) (by change 0 ≤ 0 + 16; seek_omega) (by change 0 + 16 + 8 ≤ 24; seek_omega)
          rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
          refine ⟨rfl, by decide, Val.noConfusion, by decide, rfl, rfl, Val.noConfusion, ?_⟩
          refine vcBinary_i64_u32_sub rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; have := nBv.isLt; seek_omega) ?_
          refine vcCast_i64 rfl ⟨vst_int _, vcBindVal_i64 fun offK hoffK => ?_⟩
          have hoffK_i : offK.toInt = off2.toInt - (nBv.toNat : Int) := by
            rw [hoffK, BitVec.toInt_sub, hn64_i]
            exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
          dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
          rw [exitBlock_same_len]
          refine ⟨rfl, rfl, offK, .int .u32 nBv, xHaveA - nBv.toNat, xPosA + (nBv.toNat : Int), rfl, heffK3,
            hsxK3.readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by seek_omega)),
            hsxK3.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) hxpk_i,
            by seek_omega, by seek_omega, by seek_omega, by seek_omega, (fun hc => by cases hc), fun h0 => by have := (hsz0A h0).2.2.2.1; seek_omega, fun ⟨hp, _⟩ => ?_,
            fun hne => by rcases hn_or with h1 | h1 <;> seek_omega⟩
          obtain ⟨hle2s, hnx2⟩ := hreadK2 hp
          exact ⟨hle2s, hnx2.imp id fun hx ob oblk hob hoblk => let ⟨xo, hxf, h1, h2⟩ := hx ob oblk hob hoblk
            ⟨xo, by unfold readField? at hxf ⊢; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_next, ← h.base.prog_tags_eq] at hxf ⊢; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hxf ⊢
                    rw [readVal_eq_of_memMutRange hmutK3 hsxK2.blk_some.choose_spec hgz_ne_errA (by decide) (Or.inr (by rw [sizeofTy_ptr]; change 8 + 8 ≤ 0 + 16; seek_omega))]; exact hxf, h1, h2⟩⟩
    · simp only [show ¬ ((31153 : Int) = 7247) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
      refine ⟨rfl, rfl, off2, .undef, xHaveA, xPosA, rfl, (OSLocalEffect.refl mA osA).mono (fun _ _ hc => False.elim (inMutRanges_nil _ _ hc)) (fun _ hc => False.elim (touchesBlock_nil _ hc)) (fun _ hc => hc) (fun _ hc => hc),
        hhaveA, hposA, by seek_omega, by seek_omega, b8A, b9A, fun _ => ⟨b10A rfl, by rcases Nat.eq_zero_or_pos sizeA with h0 | hp; exact (hsz0A h0).2.2.2.1; exact (hwriteA ⟨hp, rfl⟩).2.1, rfl⟩,
        fun h0 => (hsz0A h0).2.2.2.1, fun ⟨_, hc⟩ => (by cases hc),
        fun _ => (Nat.eq_zero_or_pos sizeA).elim (fun h0 => (hsz0A h0).2.2.2.1) (fun hp => (hwriteA ⟨hp, rfl⟩).2.1)⟩
  · exact gzseek64_tail2_vc h userExt hinv0 hfresh hgz_ne_errA hstrA hinvA0 hlibA heffA hsafeA f1A f3A hk

end Zlib.Proof
