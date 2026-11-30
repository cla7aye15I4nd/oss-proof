import Zlib.Proof.Deflate.Api.Params.Params23

/-!
# `deflateParams` segment 4b–4d, structure of the S7a then-block (`Zlib.Proof.DeflateApiParams24`)

`dapInnerHyp_of`: `DapInnerHyp` from the two branch segments `DapSlideHyp` (`matches == 1`: `slide_hash(s)`)
and `DapClearHyp` (`CLEAR_HASH(s)`), each yielding `DapR6`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.GzlibCore

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def dapIf2 : AnnStmt :=
  match dapInnerThen with
  | .block (a :: _) => a
  | _ => .block []

def dapSlideStmt : AnnStmt :=
  match dapIf2 with
  | .ifStmt _ t _ => t
  | _ => .block []

def dapClearStmt : AnnStmt :=
  match dapIf2 with
  | .ifStmt _ _ (some f) => f
  | _ => .block []

def DapJ6 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m1 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits) (dw : DeflateWitness) (fnm : String)
    (s' : SymState) : Prop :=
  ∃ m2, s' = ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m2, os⟩ ∧ DapR6 prog gEnv m0 os0 m m1 m2 os sb soff lv st lv' dw

/-- The common premises of the two branch segments. -/
def DapBranchCtx (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m mc m1 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits) (dw : DeflateWitness) (k : Nat) : Prop :=
  DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] ∧
  DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
  MemBlocksUnchanged m mc ∧ LibGlobalsOk prog gEnv m0 os0 mc os ∧
  0 ≤ lv'.toInt ∧ lv'.toInt ≤ 9 ∧ 0 ≤ st.toInt ∧ st.toInt ≤ 4 ∧
  readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int) ∧ k ≤ 9 ∧
  ((m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw) ∧
  readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some 0 ∧ lv'.toInt ≠ 0

/-- Named hypothesis (segment 4b): `slide_hash(s)` for `matches == 1`. -/
def DapSlideHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (m mc m1 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) (k : Nat) (fnm : String),
    DapBranchCtx prog gEnv m0 os0 m mc m1 os sb soff lv st lv' dw k →
    readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "matches" = some 1 →
    vcStmtGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      { K with normal := DapJ6 prog gEnv m0 os0 m m1 os sb soff lv st lv' dw fnm }
      ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m1, os⟩ dapSlideStmt

/-- Named hypothesis (segment 4c): `CLEAR_HASH(s)` for `matches ≥ 2`. -/
def DapClearHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (m mc m1 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) (k : Nat) (fnm : String) (mt : Nat),
    DapBranchCtx prog gEnv m0 os0 m mc m1 os sb soff lv st lv' dw k →
    readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "matches" = some mt → 2 ≤ mt →
    vcStmtGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      { K with normal := DapJ6 prog gEnv m0 os0 m m1 os sb soff lv st lv' dw fnm }
      ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m1, os⟩ dapClearStmt

theorem dap_u32_lit_eq {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a : Nat} (ha : a < 2 ^ 32) {n : Nat} (hn : n < 2 ^ 31) {t1 : CTy}
    (ht1 : t1.intKind? = some .u32) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .eq (a : Int) (n : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u32 (BitVec.ofNat 32 a)) t1 (Sem.ofIntCast .i32 (n : Int)) (.int .i32) K := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  have hsz : (BitVec.ofNat 32 a).toNat = a := by simp [Nat.mod_eq_of_lt ha]
  have hnn : (BitVec.ofInt 32 (BitVec.ofNat 32 n).toInt).toNat = n := by
    rw [BitVec.ofInt_toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, hsz]
  refine ⟨trivial, ?_⟩
  rw [hnn]; exact hk

/-- Block-level continuation (exit with the 5 registers of `dapRegs3`). -/
def dapKb5 (K : ContPost) (r : RegEnv) : ContPost :=
  { normal := fun _ => True
    onBreak := fun s' => K.onBreak (s'.exitBlock r.length 0)
    onContinue := fun s' => K.onContinue (s'.exitBlock r.length 0)
    onReturn := K.onReturn
    onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length 0) }

theorem dapInnerHyp_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (hS : DapSlideHyp h userExt fd) (hC : DapClearHyp h userExt fd) : DapInnerHyp h userExt fd := by
  intro K m mc m1 os sb soff lv st lv' dw k mt fnm hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9 hmid hl0 hnz hmt hmt0
  have hok_d := internalStateLayoutOK_of_init h
  have ctx : DapBranchCtx prog gEnv m0 os0 m mc m1 os sb soff lv st lv' dw k :=
    ⟨hpre, hinv, hmu, hlibc, a1, a2, a3, a4, hlv, hk9, hmid, hl0, hnz⟩
  obtain ⟨hmt32, _⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hmt
  have rMT := dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl hmt
  rw [show dapInnerThen = .block ([dapIf2] ++
      [.expr (.assign .eq ((CExpr.var "s").arrow "matches") (.lit 0))]) from rfl]
  rw [vcStmtGen_block_cons_mk' (by intro hc; cases hc)]
  refine vcStmtListGen_append (J := DapJ6 prog gEnv m0 os0 m m1 os sb soff lv st lv' dw fnm)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · rw [vcStmtListGen_singleton_mk]
    rw [show dapIf2 = .ifStmt (.binary .eq ((CExpr.var "s").arrow "matches") (.lit 1)) dapSlideStmt
      (some dapClearStmt) from rfl]
    rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
    apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "matches")
      (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
      (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
    · exact rMT
    rw [vcExprR_lit_mk]
    refine dap_u32_lit_eq (n := 1) hmt32 (by decide) (by rfl) ?_
    by_cases e1 : mt = 1
    · subst e1
      rw [show Sem.cmpOrd .eq ((1 : Nat) : Int) ((1 : Nat) : Int) = true from rfl]
      simp only [↓reduceIte]
      refine vcBranch_int_ne_zero (by decide) ?_
      exact hS (dapKb5 K (dapRegs3 sb soff lv' st dw.stBid fnm)) m mc m1 os sb soff lv st lv' dw k fnm ctx hmt
    · have hc' : Sem.cmpOrd .eq (mt : Int) ((1 : Nat) : Int) = false := by
        simp only [Sem.cmpOrd]; simp; omega
      rw [hc']; simp only [Bool.false_eq_true, ↓reduceIte]
      refine vcBranch_int_eq_zero rfl ?_
      exact hC (dapKb5 K (dapRegs3 sb soff lv' st dw.stBid fnm)) m mc m1 os sb soff lv st lv' dw k fnm mt ctx hmt (by omega)
  · rintro s' ⟨m2, rfl, R6⟩
    exact dap_matches0 h userExt fd R6 (fun m3 R7 => ⟨m3, rfl, R7⟩)

end Zlib.Proof.DeflateApiParams
