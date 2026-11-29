import Zlib.Proof.GzreadLookVC1

/-! # `gz_look`, segment 2: `if (state->size == 0)` (`Zlib.Proof.GzreadLookVC2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_u32_lit0_eq {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {sz : Nat} (hsz : (BitVec.ofNat 32 sz).toNat = sz) {t1 : CTy} (ht1 : t1.intKind? = some .u32) {T F : Prop}
    (heq : sz = 0 → T) (hne : sz ≠ 0 → F) :
    vcBinary cfg tags m .eq (.int .u32 (BitVec.ofNat 32 sz)) t1 (Sem.ofIntCast .i32 0) (.int .i32)
      (fun v _ => vcBranch v T F) := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, hsz,
    show (BitVec.ofInt 32 0).toInt = 0 by decide, show (BitVec.ofInt 32 0).toNat = 0 by decide]
  refine ⟨trivial, ?_⟩
  by_cases hc : sz = 0
  · subst hc; simp only [Sem.cmpOrd, beq_self_eq_true, decide_true, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) (heq rfl)
  · have hne_i : ((sz : Int) == ((0 : Nat) : Int)) = false := beq_false_of_ne (by omega)
    simp only [Sem.cmpOrd, hne_i, Bool.false_eq_true]; exact vcBranch_int_eq_zero rfl (hne hc)

/-- `gz_look` once the buffers exist (`state->size != 0`): everything after the allocation block. -/
def GzLookMainVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
    { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
        ("state", .ptr gz 0, gzLookStateTy)],
      stack := [], mem := m, os := os }
    (gzLookBodyList.drop 2)

theorem gzLook_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (Hinit : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookRestVC prog strict contracts gEnv k m os gw.gzBid)
    (Hmain : ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainVC prog strict contracts gEnv k m os gw.gzBid) :
    GzLookRestVC prog strict contracts gEnv k m os gw.gzBid := by
  obtain ⟨gw', hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  rcases hstep.2.1 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, size, _, _, _, _, _, _, _, _, _, _,
    _, _, f3, _⟩
  rw [← hargs] at f3 hgz_blk hpath_f
  by_cases hs0 : size = 0
  · subst hs0; exact Hinit f3
  have hok_g := gzStateLayoutOK_of_init h
  have hsz_rv := (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f3).2
  have hsat := (gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hsz_rv
  have hsz_nat : (BitVec.ofNat 32 size).toNat = size := by
    have := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl f3; exact Nat.mod_eq_of_lt this
  unfold GzLookRestVC
  dsimp only [gzLookBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprR; gz_read h, hsat, "size"; rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit0_eq hsz_nat rfl (fun h0 => absurd h0 hs0) (fun _ => ?_)
  exact Hmain size f3 hs0

theorem gzLookBodyVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookRestVC prog false specs.toContracts gEnv
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (MS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainVC prog false specs.toContracts gEnv
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookRestVC prog true specs.toTermSpecs.toContracts gEnv
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (MT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainVC prog true specs.toTermSpecs.toContracts gEnv
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    GzLookBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs :=
  ⟨fun m os gw hp => gzLook_rest h hp (IS m os gw hp) (MS m os gw hp),
    fun m os gw hp hb => gzLook_rest h hp (IT m os gw hp hb) (MT m os gw hp hb)⟩

end Zlib.Proof
