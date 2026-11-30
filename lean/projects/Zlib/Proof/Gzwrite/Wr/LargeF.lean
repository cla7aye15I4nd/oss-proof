import Zlib.Proof.Gzwrite.Wr.LargeE

/-! # `gz_write`, large-write loop body, part 3 (`Zlib.Proof.GzwriteWrLargeF`)

`n -= state->strm.avail_in;` (`gzww_large_b5`), and `GzwwLargeB5Hyp` from the named continuation
`GzwwLargeB6Hyp` (`state->x.pos += n; len -= n; if (ret == -1) { … }`).  Helper VC lemmas for the remaining
statements: `gzww_vcBinary_i64_add_u32` (`x.pos += n`, no signed overflow since `n ≤ len ≤ GZ_OFF_MAX - x.pos`),
`gzww_vcBinary_u64_u32_sub` (`len -= n`). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzww_vcBinary_u32_sub_t {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {t2 : CTy} (ht2 : t2.intKind? = some .u32) {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a - b)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 a) (.int .u32) (.int .u32 b) t2 K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; rw [ht2]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) - BitVec.ofInt 32 (↑b.toNat) = a - b by simp) ▸ hk

theorem gzww_vcBinary_i64_add_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {p : BitVec 64} {nb : BitVec 32}
    {t1 : CTy} (ht1 : t1.intKind? = some .i64) (hr : IntKind.i64.inRange (p.toInt + nb.toNat) = true)
    {K : Val → CTy → Prop} (hk : K (.int .i64 (p + BitVec.ofNat 64 nb.toNat)) (.int .i64)) :
    vcBinary cfg tags m .add (.int .i64 p) t1 (.int .u32 nb) (.int .u32) K := by
  have hua : IntKind.i64.usualArith IntKind.u32 = .i64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true, BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  have e2 : (BitVec.ofNat 64 nb.toNat).toInt = (nb.toNat : Int) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; have := nb.isLt; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨fun _ => by rw [e2]; exact hr, hk⟩

theorem gzww_vcBinary_u64_u32_sub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64} {b : BitVec 32}
    {t1 : CTy} (ht1 : t1.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk : K (.int .u64 (a - BitVec.setWidth 64 b)) (.int .u64)) :
    vcBinary cfg tags m .sub (.int .u64 a) t1 (.int .u32 b) (.int .u32) K := by
  have hua : IntKind.u64.usualArith IntKind.u32 = .u64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hk

/-- The large-loop body from `state->x.pos += n;` on. -/
def gzwwLargeBodyRest6 (L : Nat → Option LoopAnn) : List AnnStmt :=
  match gzwwLargeBody L with
  | .block ss => ss.drop 5
  | _ => []

/-- `n -= state->strm.avail_in;` (`n` becomes the number of consumed bytes). -/
theorem gzww_large_b5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    (hl1 : L 1 = some (gzwwLargeAnn (GzwwLargeP prog gEnv m0 os0)))
    {gz : BlockId} {bufPtr : Val} {l len : BitVec 64} {roomV : Val} {r nb : BitVec 32} {m8 : Mem} {os8 : OSState}
    {k' : ContPost} {a8 : Nat}
    (hz8 : StructAt prog.tags m8 gz 136 zStreamSchema true
      (FieldVals.empty.set "avail_in" (.int .u32 (BitVec.ofNat IntKind.u32.bits a8))))
    (ha8 : a8 ≤ nb.toNat)
    (H6 : ∀ c : BitVec 32, c.toNat = nb.toNat - a8 →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := ("n", .int .u32 c, .int .u32) :: gzwwRegs gz bufPtr l len roomV (.int .i32 r), stack := [],
          mem := m8, os := os8 } (gzwwLargeBodyRest6 L)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := ("n", .int .u32 nb, .int .u32) :: gzwwRegs gz bufPtr l len roomV (.int .i32 r), stack := [],
          mem := m8, os := os8 } (gzwwLargeBodyRest5 L) := by
  unfold gzwwLargeBodyRest6 gzwwLargeBody gzwwLargeList gzwwLarge at H6
  unfold gzwwLargeBodyRest5 gzwwLargeBody gzwwLargeList gzwwLarge
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at H6 ⊢
  simp only [hl1, Nat.zero_add, List.contains, List.elem, Bool.false_eq_true, ↓reduceIte, List.drop] at H6 ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some]
  refine vcExprR_member_arrow_strm_avail_in h rfl (by decide) hz8 (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, Val.noConfusion, gzww_vcBinary_u32_sub_t rfl ?_⟩
  refine gzww_vcCast_u32_u32 rfl ⟨vst_int _, gzww_vcBindVal_u32 fun c hc => ?_⟩
  have hcN : c.toNat = nb.toNat - a8 := by
    rw [hc]
    show (nb - BitVec.ofNat 32 a8).toNat = nb.toNat - a8
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := nb.isLt
    omega
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, Bool.false_eq_true]
  exact H6 c hcN

/-- The remaining obligation of one large-write iteration, from the state after `n -= avail_in`
(`n` = consumed bytes): `state->x.pos += n; len -= n; if (ret == -1) { … }`. -/
def GzwwLargeB6Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (L : Nat → Option LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64) (roomV : Val)
    (m6 : Mem) (os6 : OSState) (gw6 : GzWitness),
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m6 os6 gw6 →
    ∀ (k : ContPost), k.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn →
    ∀ (l : BitVec 64) (kk : ContPost), kk.onReturn = k.onReturn →
      (∀ l' rt' m' os', GzwwLargeP prog gEnv m0 os0 gw.gzBid bufPtr len m6 os6 bufPtr l' m' os' →
        (l' ≠ 0 → l'.toNat < l.toNat) →
        kk.normal { regs := gzwwRegs gw.gzBid bufPtr l' len roomV rt', stack := [], mem := m', os := os' }) →
    ∀ (nb : BitVec 32), nb.toNat = min l.toNat (2 ^ 32 - 1) →
    ∀ k' : ContPost, k'.onReturn = kk.onReturn → (∀ s, kk.normal (s.exitBlock 6 0) → k'.normal s) →
    ∀ (m8 : Mem) (os8 : OSState) (gw8 : GzWitness) (r : BitVec 32) (a8 : Nat) (bb : BlockId) (o' : Int64),
      FrozenGzWriteStepPostCore false prog gEnv m0 os0 m6 os6 gw6 m8 os8 gw8 → gw8.gzBid = gw.gzBid →
      l.toNat ≤ len.toNat →
      (∃ sz, readNatField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz) →
      readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
      (∃ p, readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p ∧ 0 ≤ p ∧
        (l.toNat : Int) ≤ 2 ^ 63 - 1 - p) →
      readNatField? prog.tags m8 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a8 → a8 ≤ nb.toNat →
      (r.toInt = 0 → a8 = 0) → (r.toInt = 0 ∨ r.toInt = -1) →
      (∃ boff : Int64, bufPtr = .ptr bb boff ∧ 0 ≤ boff.toInt ∧ boff.toInt + (len.toNat : Int) < 2 ^ 63 ∧
        o' = Int64.ofInt (boff.toInt + ((len.toNat - l.toNat : Nat) : Int))) →
      readField? prog.tags m8 (.ptr gw.gzBid 136) "z_stream_s" "next_in" =
        some (.ptr bb (Int64.ofInt (o'.toInt + ((nb.toNat - a8 : Nat) : Int)))) →
      Readable m8 (.ptr bb o') l.toNat →
      DisjointFrom bufPtr (fun x => x ∈ gw8.ownedList ∨ x = os8.errnoBlk ∨ os8.strerrorBlk = some x) →
      ∀ c : BitVec 32, c.toNat = nb.toNat - a8 →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := ("n", .int .u32 c, .int .u32) :: gzwwRegs gw.gzBid bufPtr l len roomV (.int .i32 r), stack := [],
          mem := m8, os := os8 } (gzwwLargeBodyRest6 L)

theorem gzww_large_b5_of6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    (hl1 : L 1 = some (gzwwLargeAnn (GzwwLargeP prog gEnv m0 os0)))
    (HB6 : GzwwLargeB6Hyp prog gEnv m0 os0 contracts L) :
    GzwwLargeB5Hyp prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len roomV m6 os6 gw6 hstep F6 k hk l kk hkk hn nb hnb k' hk' hk'n m8 os8 gw8 r a8 bb o'
    F68 hb8 hll hsz hsk hp hav ha8 hr0 hr hbo hni hrd hdis
  have hinv8 := F68.1.2.2.2.2.2.1
  have hgzb := hinv8.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := hinv8
  rw [hb8] at hpath_f hgzb
  have hok_s := zStreamLayoutOK_of_init h
  have hz8 : StructAt prog.tags m8 gw.gzBid 136 zStreamSchema true
      (FieldVals.empty.set "avail_in" (.int .u32 (BitVec.ofNat IntKind.u32.bits a8))) := by
    have hS := gzState_to_structAt_empty h hgzb hpath_f
    have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
    have := gzState_strm_member hS hok_s; rw [h136] at this
    exact this.withField (by gz_schema_field_tac)
      (readVal_u32_of_readNatField?_schema hok_s rfl (by gz_schema_field_tac) rfl hav).2
  exact gzww_large_b5 h hl1 hz8 ha8 (fun c hc => HB6 m os gw bufPtr len roomV m6 os6 gw6 hstep F6 k hk l kk hkk hn
    nb hnb k' hk' hk'n m8 os8 gw8 r a8 bb o' F68 hb8 hll hsz hsk hp hav ha8 hr0 hr hbo hni hrd hdis c hc)

end Zlib.Proof.GzwriteWr
