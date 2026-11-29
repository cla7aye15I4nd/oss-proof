import Zlib.Proof.DeflateApiParams21

/-!
# `deflateParams` segment 4 assembly (`Zlib.Proof.DeflateApiParams22`)

* `dap_inner_if`: the S7a test `s->level == 0 && s->matches != 0`; the skip case gives `DapR7 … m1 m1`
  (`dap_R7_skip`), the taken case is the named hypothesis `DapInnerHyp` (`slide_hash` / `CLEAR_HASH`, then
  `s->matches = 0`).
* `dapTail4_of_inner`: `DapTail4` from `DapInnerHyp`, `DapExtra`-free, `DapSymHyp`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.GzlibCore

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def dapInnerIf : AnnStmt :=
  match dapLevelThen with
  | .block (a :: _) => a
  | _ => .block []

def dapInnerThen : AnnStmt :=
  match dapInnerIf with
  | .ifStmt _ t _ => t
  | _ => .block []

/-- The state after S7a. -/
def DapJ7 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m1 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits) (dw : DeflateWitness) (fnm : String)
    (s' : SymState) : Prop :=
  ∃ m2, s' = ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m2, os⟩ ∧ DapR7 prog gEnv m0 os0 m m1 m2 os sb soff lv st lv' dw

/-- The state after S7. -/
def DapJ8 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m1 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits) (dw : DeflateWitness) (fnm : String)
    (s' : SymState) : Prop :=
  ∃ m2, s' = ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m2, os⟩ ∧ DapR8 prog gEnv m0 os0 m m1 m2 os sb soff lv st lv' dw

/-- Named hypothesis (segments 4b–4d): the S7a then-block (old level 0, `matches ≠ 0`). -/
def DapInnerHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (m mc m1 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) (k : Nat) (mt : Nat) (fnm : String),
    DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int) → k ≤ 9 →
    ((m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw) →
    readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some 0 → lv'.toInt ≠ 0 →
    readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "matches" = some mt → mt ≠ 0 →
    vcStmtGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      { K with normal := DapJ7 prog gEnv m0 os0 m m1 os sb soff lv st lv' dw fnm }
      ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m1, os⟩ dapInnerThen

theorem dap_ne0_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {n : Nat} {t1 : CTy} {K : Val → CTy → Prop}
    (ht : t1.intKind? = some .u32) (hn : n < 2 ^ 32) (hk : K (.int .i32 (if n = 0 then 0 else 1)) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .u32 (BitVec.ofNat 32 n)) t1 (.int .i32 0) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  rw [ht]
  simp only [CTy.intKind?, CTy.unqual]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .u32 .i32 = .u32 := rfl
  simp only [e, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Sem.cmpOrd]
  by_cases hz : n = 0
  · subst hz; simpa using hk
  · simp only [hz, ↓reduceIte] at hk
    have hm : ((n : Int) % 2 ^ 32) = n := Int.emod_eq_of_lt (by omega) (by omega)
    simpa [e, IntKind.bits, hm, hz, Nat.mod_eq_of_lt hn] using hk

theorem dap_inner_if {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) (S : DapSymHyp prog gEnv m0 os0) (hI : DapInnerHyp h userExt fd)
    (K : ContPost)
    {m mc m1 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {k : Nat} {fnm : String} {l1 : Int}
    (hpre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hmu : MemBlocksUnchanged m mc) (hlibc : LibGlobalsOk prog gEnv m0 os0 mc os)
    (a1 : 0 ≤ lv'.toInt) (a2 : lv'.toInt ≤ 9) (a3 : 0 ≤ st.toInt) (a4 : st.toInt ≤ 4)
    (hlv : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int)) (hk9 : k ≤ 9)
    (hmid : (m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw)
    (hl1 : readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some l1)
    (hne : l1 ≠ lv'.toInt) :
    vcStmtGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      { K with normal := DapJ7 prog gEnv m0 os0 m m1 os sb soff lv st lv' dw fnm }
      ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m1, os⟩ dapInnerIf := by
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, hinv1, _, _⟩ := dap_mid_basics hpre hinv hmu hlibc hmid
  obtain ⟨_, _, _, _, _, ⟨mt, rmt⟩, _, _⟩ := dap_inv_pieces hinv1
  obtain ⟨hlo, hhi, _⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hl1
  obtain ⟨hmt32, _⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl rmt
  have rLV := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hl1
  have rMT := dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl rmt
  have hthen := fun (h0 : readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some 0)
      (hnz : lv'.toInt ≠ 0) (hz : mt ≠ 0) =>
    hI K m mc m1 os sb soff lv st lv' dw k mt fnm hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9 hmid h0 hnz rmt hz
  have hskip := fun hs => dap_R7_skip h S hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9 hmid hl1 hne rmt hs
  dsimp only [dapInnerThen] at hthen
  dsimp only [dapInnerIf, dapLevelThen, dapStmts, dapAnn, dapCfg, deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    at hthen ⊢
  simp only [List.drop] at hthen ⊢
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "level")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rLV
  rw [vcExprR_lit_mk]
  refine dm_eqi ?_
  have hI1 : (BitVec.ofInt IntKind.i32.bits l1).toInt = l1 := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hI1, show (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 by decide]
  by_cases hl0 : l1 = 0
  · subst hl0
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true, true_implies]
    rw [vcExprR_binary_mk]
    apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "matches")
      (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
      (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
    · exact rMT
    rw [vcExprR_lit_mk]
    refine dap_ne0_u32 rfl hmt32 ?_
    by_cases hz : mt = 0
    · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true,
        true_implies]
      exact ⟨m1, rfl, hskip (fun ⟨_, h2⟩ => h2 hz)⟩
    · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
        true_implies]
      exact hthen hl1 (fun h0 => hne h0.symm) hz
  · simp only [hl0, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true,
      true_implies]
    exact ⟨m1, rfl, hskip (fun ⟨h1, _⟩ => hl0 h1)⟩

theorem dap_level_then {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) (S : DapSymHyp prog gEnv m0 os0) (hI : DapInnerHyp h userExt fd)
    (K : ContPost)
    {m mc m1 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {k : Nat} {fnm : String} {l1 : Int}
    (hpre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hmu : MemBlocksUnchanged m mc) (hlibc : LibGlobalsOk prog gEnv m0 os0 mc os)
    (a1 : 0 ≤ lv'.toInt) (a2 : lv'.toInt ≤ 9) (a3 : 0 ≤ st.toInt) (a4 : st.toInt ≤ 4)
    (hlv : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int)) (hk9 : k ≤ 9)
    (hmid : (m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw)
    (hl1 : readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some l1)
    (hne : l1 ≠ lv'.toInt) :
    vcStmtGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      { K with normal := DapJ8 prog gEnv m0 os0 m m1 os sb soff lv st lv' dw fnm }
      ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m1, os⟩ dapLevelThen := by
  rw [show dapLevelThen = .block ([dapInnerIf] ++ dapTail5) from rfl]
  rw [vcStmtGen_block_cons_mk' (by intro hc; cases hc)]
  refine vcStmtListGen_append (J := DapJ7 prog gEnv m0 os0 m m1 os sb soff lv st lv' dw fnm)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · rw [vcStmtListGen_singleton_mk]
    exact dap_inner_if h userExt fd S hI _ hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9 hmid hl1 hne
  · rintro s' ⟨m2, rfl, R7⟩
    exact dap_tail5 h userExt fd R7 (fun m3 R8 => ⟨m3, rfl, R8⟩)

/-- `DapTail4` (segments 4–5) from the S7a then-block `DapInnerHyp` and P2 `DapSymHyp`. -/
theorem dapTail4_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) (S : DapSymHyp prog gEnv m0 os0) (hI : DapInnerHyp h userExt fd) :
    DapTail4 h userExt fd := by
  intro m mc os sb soff lv st lv' dw k s' hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9 hmid
  obtain ⟨m1, rfl, hmm⟩ := hmid
  obtain ⟨_, hinv1, _, _⟩ := dap_mid_basics hpre hinv hmu hlibc hmm
  obtain ⟨_, _, _, l1, _, _, _, _, _, rl1, _⟩ := hinv1.1.2.2.2.2.2.2.2.2.2.2.2.1
  refine dap_s7_cond h userExt fd rl1 (DapJ8 prog gEnv m0 os0 m m1 os sb soff lv st lv' dw _)
    (fun hne => dap_level_then h userExt fd S hI _ hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9 hmm rl1 hne)
    (fun hE => ⟨m1, rfl, dap_R8_same h hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9 hmm (hE ▸ rl1)⟩) ?_
  rintro s'' ⟨m2, rfl, R8⟩
  exact dap_s8 h userExt fd R8

/-- The `deflateParams_safe` field; remaining: `DapInnerHyp`, `DapSafeObl`, `DapExtra`, `DapSymHyp`. -/
theorem deflateParams_safe_of_inner {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (X : DapExtra prog gEnv m0 os0) (S : DapSymHyp prog gEnv m0 os0) (hI : DapInnerHyp h userExt fd)
    (hobl : DapSafeObl prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateParams_contract :=
  deflateParams_safe_of_tail4' h fd X (dapTail4_of h userExt fd S hI) hobl

end Zlib.Proof.DeflateApiParams
