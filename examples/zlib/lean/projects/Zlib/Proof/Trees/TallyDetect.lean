import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build

namespace Zlib.Proof.TreesTallyDetect

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
open Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 4096

private abbrev sPtrCTy : CTy := .ptr (.typedef "deflate_state" (.structTy "internal_state"))

/-! ## 1. `detect_data_type` (`Zlib/Code/trees.c.lean:458–474`) -/

def DetectDataTypePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧ ∃ stBid sblk, args = [.ptr stBid 0] ∧ m.blocks stBid = some sblk ∧ 1236 ≤ sblk.size ∧
    ∀ i < 256, ∃ fc : BitVec 16, Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) = some (.int .u16 fc)

def DetectDataTypePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (_args : List Val) (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  (∃ r : BitVec 32, rv = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = 1)) ∧
  LocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False)

theorem DetectDataTypePre.of_deflateStateInvCore {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {strmPtr : Val} {dw : DeflateWitness} (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInvCore prog.tags gEnv m strmPtr dw) : DetectDataTypePre prog gEnv m0 os0 m os [.ptr dw.stBid 0] := by
  rcases hinv with ⟨_, ⟨sblk, hsb, _, _, hsz, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt573, _⟩
  exact ⟨hlib, dw.stBid, sblk, rfl, hsb, by omega, fun i hi => let ⟨fc, _, hfc, _⟩ := hlt573 i (by omega); ⟨fc, hfc⟩⟩

theorem DetectDataTypePre.of_deflateStateInv {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {strmPtr : Val} {dw : DeflateWitness} (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInv prog.tags gEnv m strmPtr dw) : DetectDataTypePre prog gEnv m0 os0 m os [.ptr dw.stBid 0] :=
  DetectDataTypePre.of_deflateStateInvCore hlib hinv.1

private def detectLoop0Ann : LoopAnn where
  inv := fun s0 meas s1 => ∃ (stBid : BlockId) (n : Nat) (bm : BV64),
    n ≤ 32 ∧ meas = 32 - n ∧ s0.regs.lookup "s" = some (.ptr stBid 0, sPtrCTy) ∧
    s1 = { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32),
                    ("block_mask", .int .u64 bm, .int .u64), ("s", .ptr stBid 0, sPtrCTy)],
           stack := [], mem := s0.mem, os := s0.os }
  meas := fun s1 => match s1.regs.lookup "n" with | some (.int .i32 bv, _) => 32 - bv.toInt.toNat | _ => 0

private def detectLoop1Ann : LoopAnn where
  inv := fun s0 meas s1 => ∃ (stBid : BlockId) (n : Nat) (bm : BV64),
    32 ≤ n ∧ n ≤ 256 ∧ meas = 256 - n ∧ s0.regs.lookup "s" = some (.ptr stBid 0, sPtrCTy) ∧
    s0.regs.lookup "block_mask" = some (.int .u64 bm, .int .u64) ∧
    s1 = { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32),
                    ("block_mask", .int .u64 bm, .int .u64), ("s", .ptr stBid 0, sPtrCTy)],
           stack := [], mem := s0.mem, os := s0.os }
  meas := fun s1 => match s1.regs.lookup "n" with | some (.int .i32 bv, _) => 256 - bv.toInt.toNat | _ => 0

private def detectAnn : AnnStmt :=
  annotateCStmt { loops := fun | 0 => some detectLoop0Ann | 1 => some detectLoop1Ann | _ => none }
    treesTU_fn_detect_data_type.body
private theorem detectAnn_erase : detectAnn.erase = treesTU_fn_detect_data_type.body :=
  erase_annotateCStmt _ treesTU_fn_detect_data_type.body

private theorem detect_post_refl {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (args : List Val) {r : BitVec 32} (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hr : r.toInt = 0 ∨ r.toInt = 1) :
    DetectDataTypePost prog gEnv m0 os0 m os args (.int .i32 r) m os :=
  ⟨⟨Nat.le_refl _, fun _ => rfl⟩, rfl, hlib, ⟨r, rfl, hr⟩, LocalEffect.refl m os⟩

private theorem vcExprR_ltree_freq_ne_zero
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {idxExpr : CExpr} {stBid : BlockId} {sblk : Block} {idx : Nat} {fc : BitVec 16}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags) (hlook : s.regs.lookup "s" = some (.ptr stBid 0, sPtrCTy))
    (hb : s.mem.blocks stBid = some sblk) (hsz : 1236 ≤ sblk.size) (hidx_lt : idx < 256)
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat (212 + 4 * idx)) (.int .u16) = some (.int .u16 fc))
    (hk : K (.int .i32 (if Sem.cmpOrd .ne (fc.toNat : Int) 0 then 1 else 0)) (.int .i32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.binary .ne (.member (.member (.index (.arrow (.var "s") "dyn_ltree") idxExpr) "fc") "freq")
        (.lit 0 .i32 .none .dec none)) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by rw [htags]; exact sizeofTy_ct_data_s
  rw [vcExprR_binary_mk]
  refine TreesBuild.vcExprR_ctData_read (baseOff := 212) (idx := idx) (foff := 0) (v := fc)
    htags rfl hsz_ct hb (by omega) (by omega) (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
    (vcExprR_arrow_array htags hlook hb fd_dyn_ltree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩) hidx hrd ?_
  rw [vcExprR_lit_mk]; have hfc_lt : fc.toNat < 65536 := fc.isLt
  exact vcBin_i32_cmp (a := (fc.toNat : Int)) (b := 0) (Or.inr (Or.inl rfl)) rfl rfl rfl
    (by dsimp [valIntNum, IntKind.signed]) rfl (by omega) (by decide) hk

private theorem vcStmtGen_return_lit_detect
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv gEnv : Env}
    {m0 m : Mem} {os0 os : OSState} (args : List Val) {r : RegEnv}
    {z : Int} {suf : LitSuffix} {rad : LitRadix} {sym? : Option String} {k : ContPost}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hk : k.onReturn = fun rv m' os' => DetectDataTypePost prog gEnv m0 os0 m os args rv m' os') (hz : z = 0 ∨ z = 1) :
    vcStmtGen true prog cfg contracts baseEnv (.int .i32) k
      { regs := r, stack := [], mem := m, os := os } (.returnStmt (some (.lit z .i32 suf rad sym?))) := by
  rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  dsimp only [CTy.isVoid, CTy.unqual, Sem.ofIntCast]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [vcCast_int_self]; simp only [SymState.exitFn_of_stack_nil, hk]
  refine detect_post_refl args hlib ?_
  rcases hz with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem detectDataType_loop0_after_vc
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s0 : SymState} {stBid : BlockId} {n mVal : Nat} {bm : BV64}
    (hs0_lu : s0.regs.lookup "s" = some (.ptr stBid 0, sPtrCTy)) (hn31 : n ≤ 31) (hmVal : mVal = 32 - n) :
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32),
                 ("block_mask", .int .u64 bm, .int .u64), ("s", .ptr stBid 0, sPtrCTy)],
        stack := [], mem := s0.mem, os := s0.os } [] []
      (.comma (.incDec .postInc (.var "n")) (.assign .shrEq (.var "block_mask") (.lit 1 .i32 .none .dec none)))
      (fun s3 _ _ => detectLoop0Ann.meas s3 < mVal ∧ detectLoop0Ann.inv s0 (detectLoop0Ann.meas s3) s3) := by
  rw [vcExprDiscard_comma_mk]
  refine vcD_var_incDec_i32 (op := .postInc) (a := (n : Int)) (a' := ((n + 1 : Nat) : Int))
    rfl (by dsimp only; omega) (by omega) (by omega) ?_
  dsimp only [RegEnv.set]; simp only [beq_iff_eq, ↓reduceIte]
  rw [vcExprDiscard_assign_var_mk]; simp only [RegEnv.lookup, String.reduceEq, beq_iff_eq, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_lit_mk]; refine ⟨List.not_mem_nil, rfl, ?_⟩
  simp only [RegEnv.lookup, String.reduceEq, beq_iff_eq, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]; refine ⟨rfl, Val.noConfusion, ?_⟩
  dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]; unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, valIntNum]; rw [show IntKind.u64.promote = .u64 from rfl]
  simp only [show IntKind.u64.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte, show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl,
    show (1 : Int).toNat = 1 from rfl]
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rw [bitVec_ofInt_toNat, vcCast_int_self]; refine ⟨⟨_, rfl⟩, fun bm' hbm' => ?_⟩
  subst hbm'; simp only [RegEnv.set, String.reduceEq, beq_iff_eq, ↓reduceIte]
  have hn1_ti : (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)).toInt = ((n + 1 : Nat) : Int) := bv32_ti_ofNat (by omega)
  have hm_eq : detectLoop0Ann.meas
      { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)), .int .i32),
                 ("block_mask", .int .u64 (bm >>> 1), .int .u64), ("s", .ptr stBid 0, sPtrCTy)],
        stack := [], mem := s0.mem, os := s0.os } = 32 - (n + 1) := by
    simp only [detectLoop0Ann, RegEnv.lookup, beq_self_eq_true, ↓reduceIte, hn1_ti, Int.toNat_natCast] <;> omega
  rw [hm_eq, hmVal]; exact ⟨by omega, stBid, n + 1, bm >>> 1, by omega, rfl, hs0_lu, rfl⟩

private theorem detectDataType_loop1_vc
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {k : ContPost} {stBid : BlockId} {sblk : Block} {bm : BV64}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hsb : m.blocks stBid = some sblk) (hsz : 1236 ≤ sblk.size)
    (hfreq : ∀ i < 256, ∃ fc : BitVec 16,
      Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) = some (.int .u16 fc))
    (hk : k.onReturn = fun rv m' os' => DetectDataTypePost prog gEnv m0 os0 m os [.ptr stBid 0] rv m' os') :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits 32), .int .i32),
                 ("block_mask", .int .u64 bm, .int .u64), ("s", .ptr stBid 0, sPtrCTy)],
        stack := [], mem := m, os := os }
      [.forLoop (some (.assign .eq (.var "n") (.lit 32 .i32 .none .dec none)))
        (some (.binary .lt (.var "n") (.lit 256 .i32 .none .dec none)))
        (some (.incDec .postInc (.var "n")))
        (.ifStmt (.binary .ne (.member (.member (.index (.arrow (.var "s") "dyn_ltree") (.var "n")) "fc") "freq")
          (.lit 0 .i32 .none .dec none)) (.returnStmt (some (.lit 1 .i32 .none .dec none))) none)
        detectLoop1Ann.inv detectLoop1Ann.meas,
       .returnStmt (some (.lit 0 .i32 .none .dec none))] := by
  rw [vcStmtListGen_cons_mk]; refine vcStmtGen_forLoop_intro ?hinit1 ?hstep1
  case hinit1 =>
    dsimp only [detectLoop1Ann]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits 32)) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; dsimp only [Sem.ofIntCast]; rw [vcCast_int_self]; exact ⟨rfl, rfl, rfl, rfl⟩) ?_
    simp only [RegEnv.set, RegEnv.lookup, beq_iff_eq, ↓reduceIte]
    exact ⟨stBid, 32, bm, by decide, by decide, rfl, rfl, rfl, rfl⟩
  case hstep1 =>
    rintro mVal1 sL1 ⟨stBid1, n1, bm1, hn1_ge, hn1_le, hmVal1, hs_lu1, hbm_lu1, rfl⟩
    have hs_lu1' := hs_lu1; have hbm_lu1' := hbm_lu1
    dsimp only [RegEnv.lookup] at hs_lu1 hbm_lu1
    simp only [String.reduceEq, beq_iff_eq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
      Val.ptr.injEq, Val.int.injEq] at hs_lu1 hbm_lu1
    rcases hs_lu1 with ⟨⟨rfl, _⟩, _⟩; dsimp only [detectLoop1Ann]
    have hn1_ti : (BitVec.ofInt IntKind.i32.bits (n1 : Int)).toInt = (n1 : Int) := bv32_ti_ofNat (by omega)
    rw [vcExprR_binary_mk]; refine vcR_var rfl rfl Val.noConfusion ?_; rw [vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := (n1 : Int)) (b := 256) (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl
      (by dsimp only [valIntNum, IntKind.signed]; exact hn1_ti) rfl (by omega) (by decide) ?_
    dsimp only [vcBranch, vcTruthy]
    by_cases hn256 : n1 < 256
    · rw [cmpOrd_lt_true (by omega : (n1 : Int) < 256), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_ifStmt_none_mk]; obtain ⟨fcn, hfcn⟩ := hfreq n1 hn256
      refine vcExprR_ltree_freq_ne_zero h.prog_tags_eq rfl hsb hsz hn256
        (vcR_var rfl rfl Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, hn1_ti⟩) hfcn ?_
      dsimp only [vcBranch, vcTruthy]
      by_cases hfcn0 : fcn.toNat = 0
      · rw [cmpOrd_ne_false (by omega : (fcn.toNat : Int) = 0), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        refine vcD_var_incDec_i32 (op := .postInc) (a := (n1 : Int)) (a' := ((n1 + 1 : Nat) : Int))
          rfl (by dsimp only; omega) (by omega) (by omega) ?_
        dsimp only [RegEnv.set]; simp only [beq_iff_eq, ↓reduceIte]
        have hn1p_ti : (BitVec.ofInt IntKind.i32.bits ((n1 + 1 : Nat) : Int)).toInt = ((n1 + 1 : Nat) : Int) := bv32_ti_ofNat (by omega)
        have hm1_eq : detectLoop1Ann.meas
            { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits ((n1 + 1 : Nat) : Int)), .int .i32),
                       ("block_mask", .int .u64 bm1, .int .u64), ("s", .ptr stBid 0, sPtrCTy)],
              stack := [], mem := m, os := os } = 256 - (n1 + 1) := by
          simp only [detectLoop1Ann, RegEnv.lookup, beq_self_eq_true, ↓reduceIte, hn1p_ti, Int.toNat_natCast] <;> omega
        have hgoal : detectLoop1Ann.meas
            { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits ((n1 + 1 : Nat) : Int)), .int .i32),
                       ("block_mask", .int .u64 bm1, .int .u64), ("s", .ptr stBid 0, sPtrCTy)],
              stack := [], mem := m, os := os } < mVal1 ∧
            detectLoop1Ann.inv
              { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits 32), .int .i32),
                         ("block_mask", .int .u64 bm, .int .u64), ("s", .ptr stBid 0, sPtrCTy)],
                stack := [], mem := m, os := os }
              (detectLoop1Ann.meas
                { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits ((n1 + 1 : Nat) : Int)), .int .i32),
                           ("block_mask", .int .u64 bm1, .int .u64), ("s", .ptr stBid 0, sPtrCTy)],
                  stack := [], mem := m, os := os })
              { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits ((n1 + 1 : Nat) : Int)), .int .i32),
                         ("block_mask", .int .u64 bm1, .int .u64), ("s", .ptr stBid 0, sPtrCTy)],
                stack := [], mem := m, os := os } := by
          rw [hm1_eq, hmVal1]; dsimp only [detectLoop1Ann]
          exact ⟨by omega, stBid, n1 + 1, bm1, by omega, by omega, rfl, hs_lu1', hbm_lu1', rfl⟩
        exact hgoal
      · rw [cmpOrd_ne_true (by omega : (fcn.toNat : Int) ≠ 0), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
        exact ⟨fun _ => vcStmtGen_return_lit_detect [.ptr stBid 0] hlib hk (Or.inr rfl),
          fun hc => False.elim (hc (by decide))⟩
    · have hn_eq256 : n1 = 256 := by omega
      subst hn_eq256
      rw [cmpOrd_lt_false (by decide : ¬ ((256 : Nat) : Int) < 256), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      rw [vcStmtListGen_singleton_mk]; exact vcStmtGen_return_lit_detect [.ptr stBid 0] hlib hk (Or.inl rfl)

theorem detectDataType_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_detect_data_type detectAnn (DetectDataTypePre prog gEnv m0 os0) (DetectDataTypePost prog gEnv m0 os0) := by
  rintro m os args _ _ ⟨hlib, stBid, sblk, rfl, hsb, hsz, hfreq⟩
  dsimp only [treesTU_fn_detect_data_type, detectAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length, List.take, List.zip,
    List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk,
    vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast, CTy.stripConst]; refine vcCast_int_pure (k2 := .u64) rfl ?_
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ⟨_, rfl⟩, fun bm0 hbm0 => ?_⟩
  subst hbm0; rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]; refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk]; refine vcStmtGen_forLoop_intro ?hinit0 ?hstep0
  case hinit0 =>
    dsimp only [detectLoop0Ann]
    refine vcD_var_assign_eq (cv := .int .i32 0#32) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; dsimp only [Sem.ofIntCast]; rw [vcCast_int_self]; exact ⟨rfl, rfl, rfl, rfl⟩) ?_
    simp only [RegEnv.set, RegEnv.lookup, beq_iff_eq, ↓reduceIte]; exact ⟨stBid, 0, _, by decide, rfl, rfl, rfl⟩
  case hstep0 =>
    rintro mVal s1 ⟨stBid', n, bm, hn_le, hmVal, hs_lu, rfl⟩
    have hs_lu0 := hs_lu; dsimp only [RegEnv.lookup] at hs_lu
    simp only [String.reduceEq, beq_iff_eq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq] at hs_lu
    rcases hs_lu with ⟨⟨rfl, _⟩, _⟩; dsimp only [detectLoop0Ann]
    have hn_ti : (BitVec.ofInt IntKind.i32.bits (n : Int)).toInt = (n : Int) := bv32_ti_ofNat (by omega)
    rw [vcExprR_binary_mk]; refine vcR_var rfl rfl Val.noConfusion ?_; rw [vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := (n : Int)) (b := 31) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl rfl rfl
      (by dsimp only [valIntNum, IntKind.signed]; exact hn_ti) rfl (by omega) (by decide) ?_
    dsimp only [vcBranch, vcTruthy]
    by_cases hn31 : n ≤ 31
    · rw [cmpOrd_le_true (by omega : (n : Int) ≤ 31), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      have hafter0 := detectDataType_loop0_after_vc (prog := prog) (cfg := zlibPointerConfig)
        (contracts := (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts)
        (baseEnv := gEnv) (bm := bm) hs_lu0 hn31 hmVal
      rw [vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk]
      refine vcR_var rfl rfl Val.noConfusion ?_; rw [vcExprR_lit_mk]; unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
      rw [usualArith_u64_l]; refine ⟨trivial, ?_⟩; dsimp only [vcBranch, vcTruthy]
      by_cases hbm_bit : BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed then bm.toInt else (bm.toNat : Int)) &&&
          BitVec.ofInt IntKind.u64.bits (if IntKind.i32.signed then (BitVec.ofInt IntKind.i32.bits 1).toInt else ((BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) = 0
      · exact ⟨fun hne => False.elim (hne hbm_bit), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => hafter0⟩⟩
      · refine ⟨fun _ => ?_, fun hnn => False.elim (hnn hbm_bit)⟩
        rw [vcExprR_paren_mk]; obtain ⟨fc, hfc⟩ := hfreq n (by omega)
        refine vcExprR_ltree_freq_ne_zero h.prog_tags_eq rfl hsb hsz (by omega)
          (vcR_var rfl rfl Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, hn_ti⟩) hfc ?_
        dsimp only [vcBranch, vcTruthy]
        by_cases hfc0 : fc.toNat = 0
        · rw [cmpOrd_ne_false (by omega : (fc.toNat : Int) = 0), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
          exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => hafter0⟩⟩
        · rw [cmpOrd_ne_true (by omega : (fc.toNat : Int) ≠ 0), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
          exact ⟨fun _ => ⟨fun _ => vcStmtGen_return_lit_detect [.ptr stBid 0] hlib rfl (Or.inl rfl),
            fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
    · have hn32 : n = 32 := by omega
      subst hn32
      rw [cmpOrd_le_false (by decide : ¬ ((32 : Nat) : Int) ≤ 31), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
      obtain ⟨fc9, hfc9⟩ := hfreq 9 (by decide); obtain ⟨fc10, hfc10⟩ := hfreq 10 (by decide)
      obtain ⟨fc13, hfc13⟩ := hfreq 13 (by decide)
      rw [vcExprR_logOr_mk, vcExprR_logOr_mk]
      refine vcExprR_ltree_freq_ne_zero h.prog_tags_eq rfl hsb hsz (by decide)
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩) hfc9 ?_
      dsimp only [vcBranch, vcTruthy]
      by_cases h9 : fc9.toNat = 0
      · rw [cmpOrd_ne_false (by omega : (fc9.toNat : Int) = 0), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        refine vcExprR_ltree_freq_ne_zero h.prog_tags_eq rfl hsb hsz (by decide)
          (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩) hfc10 ?_
        dsimp only [vcBranch, vcTruthy]
        by_cases h10 : fc10.toNat = 0
        · rw [cmpOrd_ne_false (by omega : (fc10.toNat : Int) = 0), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
          refine vcExprR_ltree_freq_ne_zero h.prog_tags_eq rfl hsb hsz (by decide)
            (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩) hfc13 ?_
          dsimp only [vcBranch, vcTruthy]
          by_cases h13 : fc13.toNat = 0
          · rw [cmpOrd_ne_false (by omega : (fc13.toNat : Int) = 0), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
            exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => detectDataType_loop1_vc (bm := bm) h hlib hsb hsz hfreq rfl⟩⟩
          · rw [cmpOrd_ne_true (by omega : (fc13.toNat : Int) ≠ 0), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
            exact ⟨fun _ => ⟨fun _ => vcStmtGen_return_lit_detect [.ptr stBid 0] hlib rfl (Or.inr rfl), fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
        · rw [cmpOrd_ne_true (by omega : (fc10.toNat : Int) ≠ 0), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
          exact ⟨fun _ => ⟨fun _ => ⟨fun _ => vcStmtGen_return_lit_detect [.ptr stBid 0] hlib rfl (Or.inr rfl), fun hc => False.elim (hc (by decide))⟩,
            fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
      · rw [cmpOrd_ne_true (by omega : (fc9.toNat : Int) ≠ 0), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
        exact ⟨fun _ => ⟨fun _ => ⟨fun _ => vcStmtGen_return_lit_detect [.ptr stBid 0] hlib rfl (Or.inr rfl), fun hc => False.elim (hc (by decide))⟩,
          fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩

private theorem detectDataType_hext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      DetectDataTypePost prog gEnv m0 os0 m0' os0' args rv m1 os' → DetectDataTypePost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  rintro m0' m1 m2 os0' os' args rv hnb hblks ⟨hmu, rfl, hlib, hrv, _⟩
  have hmu2 : MemBlocksUnchanged m0' m2 := ⟨Nat.le_trans hmu.1 hnb, fun b => (hblks b).trans (hmu.2 b)⟩
  exact ⟨hmu2, rfl, LibGlobalsOk.congr_blocks hblks hlib, hrv, LocalEffect.of_roExt (roExt_of_blocks_eq_next hmu2.1 hmu2.2)⟩

private theorem detectDataType_hpre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → DetectDataTypePre prog gEnv m0 os0 m_clean os args → DetectDataTypePre prog gEnv m0 os0 m os args := by
  rintro m_clean m os args bs hslot ⟨hlib, stBid, sblk, rfl, hsb, hsz, hfreq⟩
  have hag := hslot.agree stBid (hslot.not_mem_of_some hsb)
  exact ⟨hslot.libGlobalsOk hlib, stBid, sblk, rfl, hag.trans hsb, hsz,
    fun i hi => let ⟨fc, hfc⟩ := hfreq i hi; ⟨fc, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hfc⟩⟩

private theorem detectDataType_hdrop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
      DetectDataTypePre prog gEnv m0 os0 m_clean os args → DetectDataTypePost prog gEnv m0 os0 m os args rv m_after os' →
      DetectDataTypePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rintro m_clean m m_after os os' args rv bs hslot _ ⟨hlib_c, _⟩ ⟨hmu, rfl, hlib_a, hrv, _⟩
  have hmu_d := hslot.drop_memBlocksUnchanged hmu
  exact ⟨hmu_d, rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, hrv, LocalEffect.of_roExt (roExt_of_blocks_eq_next hmu_d.1 hmu_d.2)⟩

noncomputable def detectDataTypeSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn_detect_data_type
      (DetectDataTypePre prog gEnv m0 os0) (DetectDataTypePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_detect_data_type detectAnn (DetectDataTypePre prog gEnv m0 os0) (DetectDataTypePost prog gEnv m0 os0)
    h.prog_fns_detect_data_type detectAnn_erase
    (fun p hp => by simp [treesTU_fn_detect_data_type] at hp; subst hp; rfl) (Or.inl rfl)
    (fun _ _ ⟨_, rfl, _, _, heff⟩ =>
      ⟨[], fun _ => False, fun _ => False, fun _ => False, heff, fun x _ => ⟨fun ht => touchesBlock_nil x ht, id⟩⟩)
    detectDataType_hext detectDataType_hpre detectDataType_hdrop (detectDataType_vcFn h userExt)

/-! ## 2. Two-Block Framing (`TwoBlkMut`) & Symbol Frequency Algebra -/

structure TwoBlkMut (m m' : Mem) (b1 b2 : BlockId) (P1 P2 : Nat → Prop) : Prop where
  hne : b1 ≠ b2
  nextLe : m.nextBlock ≤ m'.nextBlock
  otherEq : ∀ b, b ≠ b1 → b ≠ b2 → m'.blocks b = m.blocks b
  blk1Rel : ∀ s0, m.blocks b1 = some s0 → ∃ s1, m'.blocks b1 = some s1 ∧ BlockMetaEq s0 s1 ∧ ∀ i, ¬ P1 i → s1.bytes i = s0.bytes i
  blk2Rel : ∀ p0, m.blocks b2 = some p0 → ∃ p1, m'.blocks b2 = some p1 ∧ BlockMetaEq p0 p1 ∧ ∀ i, ¬ P2 i → p1.bytes i = p0.bytes i

theorem TwoBlkMut.split {m m' : Mem} {b1 b2 : BlockId} {P1 P2 : Nat → Prop} (h : TwoBlkMut m m' b1 b2 P1 P2) :
    ∃ m_mid, BlkMut m m_mid b1 P1 ∧ BlkMut m_mid m' b2 P2 := by
  refine ⟨{ nextBlock := m'.nextBlock, blocks := fun b => if b = b2 then m.blocks b2 else m'.blocks b,
            fresh := fun b hb => by
              by_cases hb2 : b = b2
              · subst hb2; simp [m.fresh _ (Nat.le_trans h.nextLe hb)]
              · simp [hb2, m'.fresh b hb] },
    ⟨h.nextLe, fun b hn1 => ?_, fun s0 hs0 => ?_⟩, ⟨Nat.le_refl _, fun b hn2 => ?_, fun p0 hp0 => ?_⟩⟩
  · dsimp only; by_cases hb2 : b = b2
    · subst hb2; simp
    · simp [hb2, h.otherEq b hn1 hb2]
  · obtain ⟨s1, hs1, hm, hb⟩ := h.blk1Rel s0 hs0; exact ⟨s1, by dsimp only; simp [h.hne, hs1], hm, hb⟩
  · dsimp only; simp [hn2]
  · dsimp only at hp0; simp only [↓reduceIte] at hp0; exact h.blk2Rel p0 hp0

theorem TwoBlkMut.mono {m m' : Mem} {b1 b2 : BlockId} {P1 Q1 P2 Q2 : Nat → Prop}
    (h : TwoBlkMut m m' b1 b2 P1 P2) (h1 : ∀ i, P1 i → Q1 i) (h2 : ∀ i, P2 i → Q2 i) : TwoBlkMut m m' b1 b2 Q1 Q2 :=
  ⟨h.hne, h.nextLe, h.otherEq,
   fun s0 hs0 => let ⟨s1, hs1, hm, hb⟩ := h.blk1Rel s0 hs0; ⟨s1, hs1, hm, fun i hn => hb i (hn ∘ h1 i)⟩,
   fun p0 hp0 => let ⟨p1, hp1, hm, hb⟩ := h.blk2Rel p0 hp0; ⟨p1, hp1, hm, fun i hn => hb i (hn ∘ h2 i)⟩⟩

theorem TwoBlkMut.trans {m1 m2 m3 : Mem} {b1 b2 : BlockId} {P1 Q1 P2 Q2 : Nat → Prop}
    (h12 : TwoBlkMut m1 m2 b1 b2 P1 P2) (h23 : TwoBlkMut m2 m3 b1 b2 Q1 Q2) :
    TwoBlkMut m1 m3 b1 b2 (fun i => P1 i ∨ Q1 i) (fun i => P2 i ∨ Q2 i) :=
  ⟨h12.hne, Nat.le_trans h12.nextLe h23.nextLe, fun b hn1 hn2 => (h23.otherEq b hn1 hn2).trans (h12.otherEq b hn1 hn2),
   fun s0 hs0 => let ⟨s1, hs1, hm1, hb1⟩ := h12.blk1Rel s0 hs0; let ⟨s2, hs2, hm2, hb2⟩ := h23.blk1Rel s1 hs1
     ⟨s2, hs2, BlockMetaEq.trans hm1 hm2, fun i hn => (hb2 i (hn ∘ Or.inr)).trans (hb1 i (hn ∘ Or.inl))⟩,
   fun p0 hp0 => let ⟨p1, hp1, hm1, hb1⟩ := h12.blk2Rel p0 hp0; let ⟨p2, hp2, hm2, hb2⟩ := h23.blk2Rel p1 hp1
     ⟨p2, hp2, BlockMetaEq.trans hm1 hm2, fun i hn => (hb2 i (hn ∘ Or.inr)).trans (hb1 i (hn ∘ Or.inl))⟩⟩

theorem TwoBlkMut.of_blkMut1 {m m' : Mem} {b1 b2 : BlockId} {P1 : Nat → Prop}
    (hne : b1 ≠ b2) (h : BlkMut m m' b1 P1) : TwoBlkMut m m' b1 b2 P1 (fun _ => False) :=
  ⟨hne, h.nextLe, fun b hn1 _ => h.otherEq b hn1, h.blkRel,
   fun p0 hp0 => ⟨p0, (h.otherEq b2 hne.symm).trans hp0, BlockMetaEq.refl p0, fun _ _ => rfl⟩⟩

theorem TwoBlkMut.of_blkMut2 {m m' : Mem} {b1 b2 : BlockId} {P2 : Nat → Prop}
    (hne : b1 ≠ b2) (h : BlkMut m m' b2 P2) : TwoBlkMut m m' b1 b2 (fun _ => False) P2 :=
  ⟨hne, h.nextLe, fun b _ hn2 => h.otherEq b hn2,
   fun s0 hs0 => ⟨s0, (h.otherEq b1 hne).trans hs0, BlockMetaEq.refl s0, fun _ _ => rfl⟩, h.blkRel⟩

theorem TwoBlkMut.to_localEffect {m m' : Mem} {os : OSState} {b1 b2 : BlockId} {P1 P2 : Nat → Prop} {s0 p0 : Block}
    (hs0 : m.blocks b1 = some s0) (hp0 : m.blocks b2 = some p0) (h : TwoBlkMut m m' b1 b2 P1 P2) :
    LocalEffect m m' os os [] (fun b => b = b1 ∨ b = b2) (fun _ => False) (fun _ => False) := by
  refine ⟨h.nextLe, rfl, fun b _ _ hn _ => h.otherEq b (hn ∘ Or.inl) (hn ∘ Or.inr), ?_, fun _ => False.elim, ?_⟩
  · rintro b blk hb (ht | rfl | rfl) _
    · exact False.elim (touchesBlock_nil b ht)
    · obtain ⟨s1, hs1, hmeta, _⟩ := h.blk1Rel blk hb; exact ⟨s1, hs1, hmeta, fun hn => False.elim (hn (Or.inl rfl))⟩
    · obtain ⟨p1, hp1, hmeta, _⟩ := h.blk2Rel blk hb; exact ⟨p1, hp1, hmeta, fun hn => False.elim (hn (Or.inr rfl))⟩
  · intro b _ hnone hsome
    by_cases e1 : b = b1; · subst e1; rw [hs0] at hnone; cases hnone
    by_cases e2 : b = b2; · subst e2; rw [hp0] at hnone; cases hnone
    rw [h.otherEq b e1 e2, hnone] at hsome; cases hsome

theorem TwoBlkMut.to_framePreserved {m m' : Mem} {b1 b2 : BlockId} {P1 P2 : Nat → Prop}
    (h : TwoBlkMut m m' b1 b2 P1 P2) : FramePreserved m m' (fun b => b = b1 ∨ b = b2) :=
  ⟨fun b _ hn => h.otherEq b (hn ∘ Or.inl) (hn ∘ Or.inr),
   fun b _ hnone hsome hn => by rw [h.otherEq b (hn ∘ Or.inl) (hn ∘ Or.inr), hnone] at hsome; cases hsome⟩

theorem TwoBlkMut.to_stackPostPreserved {m m' : Mem} {b1 b2 : BlockId} {P1 P2 : Nat → Prop} {s0 p0 : Block}
    (hs0 : m.blocks b1 = some s0) (hk1 : s0.kind = .heap) (hp0 : m.blocks b2 = some p0) (hk2 : p0.kind = .heap)
    (h : TwoBlkMut m m' b1 b2 P1 P2) : StackPostPreserved m m' (fun _ => False) := by
  refine ⟨h.nextLe, fun b blk hb hst => ?_⟩
  have hn1 : b ≠ b1 := fun e => by subst e; rw [hs0, Option.some.injEq] at hb; subst hb; rw [hk1] at hst; cases hst
  have hn2 : b ≠ b2 := fun e => by subst e; rw [hp0, Option.some.injEq] at hb; subst hb; rw [hk2] at hst; cases hst
  exact ⟨fun _ => (h.otherEq b hn1 hn2).trans hb, blk, (h.otherEq b hn1 hn2).trans hb, hst⟩

theorem TwoBlkMut.to_noHeapLeak {m m' : Mem} {b1 b2 : BlockId} {P1 P2 : Nat → Prop} {s0 p0 : Block}
    (hs0 : m.blocks b1 = some s0) (hp0 : m.blocks b2 = some p0) (h : TwoBlkMut m m' b1 b2 P1 P2) :
    NoHeapLeak m m' (fun _ => False) := by
  intro b _ hsome _
  by_cases e1 : b = b1; · subst e1; exact Or.inl (by simp [hs0])
  by_cases e2 : b = b2; · subst e2; exact Or.inl (by simp [hp0])
  rw [h.otherEq b e1 e2] at hsome; exact Or.inl (by simp [hsome])

theorem TwoBlkMut.libGlobalsOk {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {b1 b2 : BlockId} {P1 P2 : Nat → Prop} {s0 p0 : Block}
    (hs0 : m.blocks b1 = some s0) (hk1 : s0.kind = .heap) (hp0 : m.blocks b2 = some p0) (hk2 : p0.kind = .heap)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (h : TwoBlkMut m m' b1 b2 P1 P2) : LibGlobalsOk prog gEnv m0 os0 m' os := by
  obtain ⟨m_mid, hbm1, hbm2⟩ := h.split
  exact hbm2.libGlobalsOk ((hbm1.otherEq b2 h.hne.symm).trans hp0) hk2 (hbm1.libGlobalsOk hs0 hk1 hlib)

theorem TwoBlkMut.readVal1_unchanged {tags : TypeEnv} {m m' : Mem} {b1 b2 : BlockId} {P1 P2 : Nat → Prop}
    {s0 : Block} {off : Int64} {ty : CTy} (hs0 : m.blocks b1 = some s0) (h : TwoBlkMut m m' b1 b2 P1 P2)
    (hdisj : ∀ j < sizeofTy tags ty, ¬ P1 (off.toInt.toNat + j)) : Sem.readVal tags m' b1 off ty = Sem.readVal tags m b1 off ty := by
  obtain ⟨m_mid, hbm1, hbm2⟩ := h.split
  exact (readVal_eq_of_blocks_eq tags (hbm2.otherEq b1 h.hne) _ _).trans (hbm1.readVal_unchanged hs0 hdisj)

theorem TwoBlkMut.readVal1_nat_unchanged {tags : TypeEnv} {m m' : Mem} {b1 b2 : BlockId} {P1 P2 : Nat → Prop}
    {s0 : Block} {off : Nat} {ty : CTy} (hs0 : m.blocks b1 = some s0) (h : TwoBlkMut m m' b1 b2 P1 P2) (hlt : off < 2 ^ 63)
    (hdisj : ∀ j < sizeofTy tags ty, ¬ P1 (off + j)) : Sem.readVal tags m' b1 (Int64.ofNat off) ty = Sem.readVal tags m b1 (Int64.ofNat off) ty := by
  obtain ⟨m_mid, hbm1, hbm2⟩ := h.split
  exact (readVal_eq_of_blocks_eq tags (hbm2.otherEq b1 h.hne) _ _).trans (hbm1.readVal_nat_unchanged hs0 hlt hdisj)

theorem TwoBlkMut.readField?1_unchanged {tags : TypeEnv} {m m' : Mem} {stBid pbufBid : BlockId} {P1 P2 : Nat → Prop}
    {s0 : Block} {fld : String} (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hs0 : m.blocks stBid = some s0) (h : TwoBlkMut m m' stBid pbufBid P1 P2)
    (hdisj : ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ P1 (fd.off + j)) :
    readField? tags m' (.ptr stBid 0) "internal_state" fld = readField? tags m (.ptr stBid 0) "internal_state" fld := by
  obtain ⟨m_mid, hbm1, hbm2⟩ := h.split
  exact (readField?_congr_block tags (hbm2.otherEq stBid h.hne)).trans (hbm1.readField?_unchanged hok hcomp hs0 hdisj)

/-! ### Symbol Buffer & Frequency Table Arithmetic -/

private theorem vcR_var_gen
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x : String} {v : Val} {ty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : s.regs.lookup x = some (v, ty)) (hnonAgg : isScalarPlaceTy ty = true) (hx : x ∉ mv) (hne : v ≠ .undef)
    (hk : K v ty.decay s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.var x) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_var_mk, hl, vcVarCont_some]
  exact ⟨hnonAgg, hx, hne, hk⟩

private theorem bv32_ofInt_natCast_toNat {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofInt 32 (n : Int)).toNat = n := by
  rw [BitVec.toNat_ofInt, show ((2 ^ 32 : Nat) : Int) = 4294967296 from rfl,
    Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private theorem uint8_ofNat_toNat {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by simp [Nat.mod_eq_of_lt h]

private theorem length_code_nonneg_lt (i : Nat) (hi : i < 256) :
    0 ≤ Zlib.Tables.treesH_vals__length_code[i]! ∧ Zlib.Tables.treesH_vals__length_code[i]! < 29 := by
  have hall : (List.range 256).all (fun k =>
      decide (0 ≤ Zlib.Tables.treesH_vals__length_code[k]! ∧ Zlib.Tables.treesH_vals__length_code[k]! < 29)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

private theorem dist_code_nonneg_lt (i : Nat) (hi : i < 512) :
    0 ≤ Zlib.Tables.treesH_vals__dist_code[i]! ∧ Zlib.Tables.treesH_vals__dist_code[i]! < 30 := by
  have hall : (List.range 512).all (fun k =>
      decide (0 ≤ Zlib.Tables.treesH_vals__dist_code[k]! ∧ Zlib.Tables.treesH_vals__dist_code[k]! < 30)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

private theorem bv8_ofInt_toNat_eq_toNat {z : Int} (h0 : 0 ≤ z) (h256 : z < 256) : (BitVec.ofInt 8 z).toNat = z.toNat := by
  rw [BitVec.toNat_ofInt, show ((2 ^ 8 : Nat) : Int) = 256 from rfl, Int.emod_eq_of_lt h0 h256]

private theorem symLtreeFreq_le (pblk : Block) (litBuf : Nat) : ∀ n i, symLtreeFreq pblk litBuf n i ≤ n + 1
  | 0, _ => by unfold symLtreeFreq; split <;> omega
  | n + 1, i => by unfold symLtreeFreq; dsimp only; have := symLtreeFreq_le pblk litBuf n i; split <;> split <;> omega

private theorem symDtreeFreq_le (pblk : Block) (litBuf : Nat) : ∀ n i, symDtreeFreq pblk litBuf n i ≤ n
  | 0, _ => by unfold symDtreeFreq; omega
  | n + 1, i => by
    unfold symDtreeFreq; dsimp only; have := symDtreeFreq_le pblk litBuf n i
    split
    · split <;> split <;> omega
    · omega

private theorem symDistAt_congr {p1 p2 : Block} {litBuf k : Nat}
    (h0 : p1.bytes (litBuf + 3 * k) = p2.bytes (litBuf + 3 * k))
    (h1 : p1.bytes (litBuf + 3 * k + 1) = p2.bytes (litBuf + 3 * k + 1)) :
    symDistAt p1 litBuf k = symDistAt p2 litBuf k := by unfold symDistAt; rw [h0, h1]

private theorem symLcAt_congr {p1 p2 : Block} {litBuf k : Nat}
    (h2 : p1.bytes (litBuf + 3 * k + 2) = p2.bytes (litBuf + 3 * k + 2)) :
    symLcAt p1 litBuf k = symLcAt p2 litBuf k := by unfold symLcAt; rw [h2]

private theorem symLtreeFreq_congr {p1 p2 : Block} {litBuf : Nat} :
    ∀ n, (∀ j < 3 * n, p1.bytes (litBuf + j) = p2.bytes (litBuf + j)) → ∀ i,
      symLtreeFreq p1 litBuf n i = symLtreeFreq p2 litBuf n i
  | 0, _, _ => rfl
  | n + 1, hby, i => by
    unfold symLtreeFreq
    have hd : symDistAt p1 litBuf n = symDistAt p2 litBuf n :=
      symDistAt_congr (hby (3 * n) (by omega)) (by rw [Nat.add_assoc]; exact hby (3 * n + 1) (by omega))
    have hlc : symLcAt p1 litBuf n = symLcAt p2 litBuf n :=
      symLcAt_congr (by rw [Nat.add_assoc]; exact hby (3 * n + 2) (by omega))
    rw [hd, hlc, symLtreeFreq_congr n (fun j hj => hby j (by omega)) i]

private theorem symDtreeFreq_congr {p1 p2 : Block} {litBuf : Nat} :
    ∀ n, (∀ j < 3 * n, p1.bytes (litBuf + j) = p2.bytes (litBuf + j)) → ∀ i,
      symDtreeFreq p1 litBuf n i = symDtreeFreq p2 litBuf n i
  | 0, _, _ => rfl
  | n + 1, hby, i => by
    unfold symDtreeFreq
    have hd : symDistAt p1 litBuf n = symDistAt p2 litBuf n :=
      symDistAt_congr (hby (3 * n) (by omega)) (by rw [Nat.add_assoc]; exact hby (3 * n + 1) (by omega))
    rw [hd, symDtreeFreq_congr n (fun j hj => hby j (by omega)) i]

/-! ## 3. Standalone VCGen Steppers & `DeflateStateInv` Update for `_tr_tally` -/

def TrTallyStModByte (off : Nat) : Prop :=
  (212 ≤ off ∧ off < 212 + 4 * 286 ∧ (off - 212) % 4 < 2) ∨
  (2504 ≤ off ∧ off < 2504 + 4 * 30 ∧ (off - 2504) % 4 < 2) ∨
  (5900 ≤ off ∧ off < 5904) ∨ (5928 ≤ off ∧ off < 5932)

private theorem trTally_not_mod {off sz : Nat}
    (hdisj : off + sz ≤ 212 ∨ (1356 ≤ off ∧ off + sz ≤ 2504) ∨
             (2624 ≤ off ∧ off + sz ≤ 5900) ∨ (5904 ≤ off ∧ off + sz ≤ 5928) ∨ 5932 ≤ off)
    {j : Nat} (hj : j < sz) : ¬ TrTallyStModByte (off + j) := by
  rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega

private theorem trTally_dl_not_mod {base i j : Nat} (hb : base = 212 ∨ base = 2504) (hi : i < 573) (hj : j < 2) :
    ¬ TrTallyStModByte (base + 4 * i + 2 + j) := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rcases hb with rfl | rfl <;>
    (rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)

private theorem trTally_untouched_field_disjoint {fld : String} {fd : FieldDesc}
    (hmem : fd ∈ internalStateSchema.fields) (hname : fd.name = fld)
    (hnf : fld ∉ (["sym_next", "matches", "dyn_ltree", "dyn_dtree"] : List String))
    {j : Nat} (hj : j < fd.sz) : ¬ TrTallyStModByte (fd.off + j) := by
  subst hname
  have hall : internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["sym_next", "matches", "dyn_ltree", "dyn_dtree"] : List String) ∨
        f.off + f.sz ≤ 212 ∨ (2624 ≤ f.off ∧ f.off + f.sz ≤ 5900) ∨
        (5904 ≤ f.off ∧ f.off + f.sz ≤ 5928) ∨ 5932 ≤ f.off)) = true := by decide
  rcases of_decide_eq_true (List.all_eq_true.mp hall fd hmem) with hm | h1
  · exact False.elim (hnf hm)
  · exact trTally_not_mod (by omega) hj

private theorem writeVal_u8_byte {m : Mem} {b : BlockId} {blk : Block}
    {off : Nat} {ty : CTy} (u : BitVec 8) (hnc : ty.isConst = false) (hk : ty.unqual = .int .u8)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) (hoff_sz : off + 1 ≤ blk.size) (hoff_lt : off < 2 ^ 63) :
    ∃ m' blk', Sem.writeVal m b (Int64.ofNat off) ty (.int .u8 u) = some m' ∧
      BlkMut m m' b (fun i => i = off) ∧ m'.blocks b = some blk' ∧ blk'.bytes off = .byte (UInt8.ofNat u.toNat) := by
  have hti : (Int64.ofNat off).toInt = (off : Int) := TreesBuild.int64_ofNat_toInt off hoff_lt
  have hal : Mem.isAligned blk (Int64.ofNat off) 1 = true := isAligned_of_dvd (by decide) (Nat.mod_one _) (Nat.mod_one _) hoff_lt
  have hin : Mem.inBounds blk (Int64.ofNat off) 1 = true := by
    unfold Mem.inBounds; rw [hti, Int.toNat_natCast]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hvi : Sem.valAsInt? (.int .u8 u) = some (.u8, (u.toNat : Int)) := rfl
  obtain ⟨m', hwr⟩ := writeVal_int_some hnc hk hb hrw hal hin hvi
  have hwb : m.writeBytes b (Int64.ofNat off) [.byte (UInt8.ofNat u.toNat)] = some m' := by
    have henc : Mem.encodeInt .u8 u = [.byte (UInt8.ofNat u.toNat)] := by
      unfold Mem.encodeInt; simp [IntKind.bytes, IntKind.bits, Nat.mod_eq_of_lt u.isLt]
    rw [← henc]; unfold Sem.writeVal at hwr; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits] at hwr
    simpa only [hnc, Bool.not_false, guard_true, hb, hk, CTy.unqual, CTy.intKind?, hal, hvi,
      bind, Option.bind, bitVec_ofInt_toNat] using hwr
  have hblk' := writeBytes_blocks_eq hb hwb
  refine ⟨m', _, hwr, ⟨Nat.le_of_eq (writeBytes_nextBlock hwb).symm, fun x hne => writeBytes_blocks_ne hwb hne,
    fun p0 hp0 => ?_⟩, hblk', ?_⟩
  · rw [hb, Option.some.injEq] at hp0; subst p0
    refine ⟨_, hblk', BlockMetaEq.refl blk, fun i hne => ?_⟩
    dsimp only; rw [hti, Int.toNat_natCast, List.length_singleton, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · dsimp only; rw [hti, Int.toNat_natCast, List.length_singleton,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.le_refl _, Nat.lt_succ_self _⟩), Nat.sub_self]; rfl

private theorem vcD_symBuf_push_byte
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {rhs : CExpr} {stBid pbufBid : BlockId} {sblk pblk : Block}
    {litBuf sn : Nat} {u : BitVec 8} {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags) (hne : stBid ≠ pbufBid)
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, sPtrCTy))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hpb : s.mem.blocks pbufBid = some pblk) (hprw : pblk.perm = .rw)
    (hpsz : litBuf + sn + 1 ≤ pblk.size) (hlim : litBuf + sn < 2 ^ 63) (hsn_lt : sn + 1 < 2 ^ 32)
    (hsymBuf_rd : Sem.readVal prog.tags s.mem stBid 5888
      (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) = some (.ptr pbufBid (Int64.ofNat litBuf)))
    (hsn_rd : Sem.readVal prog.tags s.mem stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)))
    (hrhs : ∀ m_sn, vcExprR prog cfg contracts baseEnv
      { regs := s.regs, stack := s.stack, mem := m_sn, os := s.os } [] [(stBid, 5900, 4)] rhs
      fun rv _ s3 mv3 mh3 =>
        s3 = { regs := s.regs, stack := s.stack, mem := m_sn, os := s.os } ∧
        mv3 = [] ∧ mh3 = [(stBid, 5900, 4)] ∧ rv = .int .u8 u)
    (hk : ∀ m' pblk',
      TwoBlkMut s.mem m' stBid pbufBid (fun i => 5900 ≤ i ∧ i < 5904) (fun i => i = litBuf + sn) →
      Sem.readVal prog.tags m' stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 1))) →
      m'.blocks pbufBid = some pblk' → pblk'.bytes (litBuf + sn) = .byte (UInt8.ofNat u.toNat) →
      K { s with mem := m' } [] [(pbufBid, Int64.ofNat (litBuf + sn), 1), (stBid, 5900, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.arrow (.var "s") "sym_next"))) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩; dsimp only at hlook hsb hpb hsymBuf_rd hsn_rd hrhs
  rw [vcExprDiscard_assign_index_mk, vcExprL_index_mk]
  refine vcExprR_stField_read htags hlook hsb fd_sym_buf (by intro _ _ hc; cases hc) rfl (by simpa using hsymBuf_rd) ?_
  dsimp only [fd_sym_buf, CTy.decay]
  rw [vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl_sn : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "sym_next" =
      some (5900, .typedef "uInt" (.int .u32)) := by
    change fieldLayout? prog.tags internalStateSchema.ty "sym_next" = _
    rw [htags]; exact internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem fd_sym_next).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl_sn]; dsimp only
  have hsz_u32 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcIncDecPlaceFinish
  rw [show Int64.ofInt ((0 : Int64).toInt + (5900 : Nat)) = (5900 : Int64) from rfl, hsz_u32]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  have hsn_rd' : Sem.readVal prog.tags m stBid 5900 (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits sn)) := by simpa [Sem.readVal, CTy.unqual] using hsn_rd
  rw [hsn_rd']; unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, valIntNum]
  rw [usualArith_u32_i32]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
  have hsn_tn : (BitVec.ofNat IntKind.u32.bits sn).toNat = sn := bv32_tn_ofNat (by omega)
  simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hsn_tn]
  have hsn_add : BitVec.ofInt IntKind.u32.bits (sn : Int) +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits (sn + 1) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 32 (sn : Int) + BitVec.ofInt 32 1).toNat = (BitVec.ofNat 32 (sn + 1)).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have h1 : (BitVec.ofInt 32 1).toNat = 1 := rfl
    rw [h1, show ((2 ^ 32 : Nat) : Int) = 4294967296 from rfl, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  rw [hsn_add]
  obtain ⟨m_sn, hwr_sn, hbm_sn, hrd_sn1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := 5900) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (BitVec.ofNat IntKind.u32.bits (sn + 1)) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega) (by decide)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by decide)
  change Sem.writeVal m stBid 5900 _ _ = some m_sn at hwr_sn; rw [hwr_sn]
  have hpb_sn : m_sn.blocks pbufBid = some pblk := (hbm_sn.otherEq pbufBid hne.symm).trans hpb
  have hvi_sn : Sem.valAsInt? (.int .u32 (BitVec.ofNat IntKind.u32.bits sn)) = some (.u32, (sn : Int)) := by
    unfold Sem.valAsInt?; dsimp only [IntKind.signed]; rw [hsn_tn]; simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [CTy.unqual]; rw [hvi_sn]
  let el := CTy.typedef "uchf" (.typedef "uch" (.int .u8))
  have hsz_u8 : sizeofTy prog.tags el = 1 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags m_sn (.ptr pbufBid (Int64.ofNat litBuf)) el (sn : Int) =
      some (.ptr pbufBid (Int64.ofNat (litBuf + sn))) := by
    unfold Sem.evalPtrAdd
    by_cases hz : ((sn : Int) == 0 && cfg.allowAddZeroAny) = true
    · simp only [hz, ↓reduceIte]; have hsn0 : sn = 0 := by simp at hz; omega
      subst hsn0; simp
    · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte, hpb_sn, hsz_u8,
        bind, Option.bind, guard, pure, Pure.pure]
      rw [TreesBuild.int64_ofNat_toInt litBuf (by omega), show max (1 : Int) ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
      simp only [decide_eq_true (by omega : (0 : Int) ≤ (litBuf : Int) + (sn : Int)),
        decide_eq_true (by omega : (litBuf : Int) + (sn : Int) ≤ (pblk.size : Int)), Bool.and_self, ↓reduceIte]
      congr 2
  dsimp only; rw [hptrAdd]; dsimp only [isAggTy, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ (hrhs m_sn)
  rintro rv rty s3 mv3 mh3 ⟨rfl, rfl, rfl, rfl⟩
  unfold vcAssignPlaceFinish; rw [hsz_u8]
  refine ⟨⟨pblk, hpb_sn⟩, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Or.inl hne, ?_⟩
  dsimp only [Sem.assignOpToBin?]; refine vcCast_int_pure (k2 := .u8) rfl ⟨⟨_, rfl⟩, ?_⟩
  rw [show BitVec.ofInt IntKind.u8.bits (valIntNum .u8 u) = u by simp [valIntNum, show IntKind.u8.signed = false from rfl]]
  obtain ⟨m', pblk', hwr_u, hbm_u, hpb', hbyte⟩ := writeVal_u8_byte (ty := el) u rfl rfl hpb_sn hprw hpsz hlim
  rw [hwr_u]
  exact hk m' pblk'
    (((TwoBlkMut.of_blkMut1 hne hbm_sn).trans (TwoBlkMut.of_blkMut2 hne hbm_u)).mono
      (fun _ hi => hi.elim id False.elim) (fun _ hi => hi.elim False.elim id))
    ((readVal_eq_of_blocks_eq prog.tags (hbm_u.otherEq stBid hne) _ _).trans hrd_sn1) hpb' hbyte

private theorem vcD_stField_inc_u32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {oldV : BitVec IntKind.u32.bits}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags) (hlook : s.regs.lookup "s" = some (.ptr stBid 0, sPtrCTy))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hrd : Sem.readVal prog.tags s.mem stBid 5928 (.int .u32) = some (.int .u32 oldV))
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => 5928 ≤ i ∧ i < 5932) →
      Sem.readVal prog.tags m' stBid 5928 (.int .u32) = some (.int .u32 (oldV + BitVec.ofNat IntKind.u32.bits 1)) →
      K { s with mem := m' } [] [(stBid, 5928, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.incDec .postInc (.arrow (.var "s") "matches")) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "matches" =
      some (5928, .typedef "uInt" (.int .u32)) := by
    change fieldLayout? prog.tags internalStateSchema.ty "matches" = _
    rw [htags]; exact internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem fd_matches).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcIncDecPlaceFinish
  rw [show Int64.ofInt ((0 : Int64).toInt + (5928 : Nat)) = (5928 : Int64) from rfl, hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd' : Sem.readVal prog.tags m stBid 5928 (.typedef "uInt" (.int .u32)) = some (.int .u32 oldV) := by
    simpa [Sem.readVal, CTy.unqual] using hrd
  rw [hrd']; unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, valIntNum]
  rw [usualArith_u32_i32]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
  simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat]
  have h1 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt = BitVec.ofNat IntKind.u32.bits 1 := rfl
  rw [h1]
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := 5928) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (oldV + BitVec.ofNat IntKind.u32.bits 1) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega) (by decide)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by decide)
  change Sem.writeVal m stBid 5928 _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1

private theorem vcD_var_dec_u32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {dist : BitVec IntKind.u32.bits} {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : s.regs.lookup "dist" = some (.int .u32 dist, .int .u32)) (hpos : 1 ≤ dist.toNat)
    (hk : K { s with regs := s.regs.set "dist" (.int .u32 (BitVec.ofNat IntKind.u32.bits (dist.toNat - 1))) (.int .u32) }
      ["dist"] []) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.incDec .postDec (.var "dist")) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk, hl, vcIncDecVarCont_some]
  refine ⟨List.not_mem_nil, Val.noConfusion, rfl, ?_⟩
  unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, valIntNum]
  rw [usualArith_u32_i32]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
  simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat]
  have hsub : dist + BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (dist.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt).toNat = 4294967295 := rfl
    have hlt : dist.toNat < 4294967296 := dist.isLt
    have h2 : (2 : Nat) ^ IntKind.u32.bits = 4294967296 := rfl
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, h2]; omega
  rw [hsub, vcCast_int_self]; refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩; subst hnv; exact hk

private theorem vcExprR_d_code
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig} {contracts : ContractEnv}
    {s : SymState} {dm1 : Nat} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 s.mem s.os)
    (hstk : s.stack = []) (hlook : s.regs.lookup "dist" = some (.int .u32 (BitVec.ofNat 32 dm1), .int .u32)) (hdm1 : dm1 ≤ 32767)
    (hdc_none : s.regs.lookup "_dist_code" = none)
    (hk : let didx := if dm1 < 256 then dm1 else 256 + dm1 / 128
          let dcode := Zlib.Tables.treesH_vals__dist_code[didx]!.toNat
          dcode < 30 → K (.int .u8 (BitVec.ofNat 8 dcode)) (.int .u8) s [] []) :
    vcExprR prog cfg contracts gEnv s [] []
      (.paren (.cond (.binary .lt (.paren (.var "dist")) (.lit 256 .i32 .none .dec none))
        (.index (.var "_dist_code") (.var "dist"))
        (.index (.var "_dist_code")
          (.binary .add (.lit 256 .i32 .none .dec none)
            (.paren (.binary .shr (.paren (.var "dist")) (.lit 7 .i32 .none .dec none))))))) K := by
  rcases s with ⟨r, stk, m, os⟩; dsimp only at hlib hstk hlook hdc_none; subst hstk
  obtain ⟨b_dc, blk_dc, hlu_dc, hm0_dc, hro_dc, _, hsz_dc, _, _, hrd_dc⟩ := h._dist_code_prop
  have hm_dc : m.blocks b_dc = some blk_dc := libGlobals_ro_block_eq h hlib hm0_dc hro_dc
  let dcEl := CTy.const_ (.typedef "uch" (.int .u8))
  have hsz_el : sizeofTy prog.tags dcEl = 1 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  have hdc_at : ∀ k < 512, Sem.readVal prog.tags m b_dc (Int64.ofNat (0 + 1 * k)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 Zlib.Tables.treesH_vals__dist_code[k]!.toNat)) ∧
      Zlib.Tables.treesH_vals__dist_code[k]!.toNat < 30 := fun k hk512 => by
    obtain ⟨bv, hrv0, hbv_eq, _⟩ := hrd_dc k hk512; obtain ⟨h0_z, hlt_z⟩ := dist_code_nonneg_lt k hk512
    have hbv_nat : bv = BitVec.ofNat 8 Zlib.Tables.treesH_vals__dist_code[k]!.toNat := by
      apply BitVec.eq_of_toNat_eq; rw [hbv_eq, bv8_ofInt_toNat_eq_toNat h0_z (by omega), bv8_tn_ofNat (by omega)]
    exact ⟨by rw [Nat.zero_add, Nat.one_mul, readVal_eq_of_blocks_eq prog.tags (hm_dc.trans hm0_dc.symm), ← hbv_nat]; exact hrv0,
      by omega⟩
  have hdm1_tn : (BitVec.ofNat 32 dm1).toNat = dm1 := bv32_tn_ofNat (by omega)
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk, vcExprR_paren_mk]
  refine vcR_var hlook rfl Val.noConfusion ?_
  rw [vcExprR_lit_mk]; unfold vcBinary vcIntBinOp
  dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
  rw [usualArith_u32_i32]; refine ⟨trivial, ?_⟩
  dsimp only [vcBranch, vcTruthy, IntKind.bits, IntKind.signed]; simp only [Bool.false_eq_true, ↓reduceIte, hdm1_tn]
  have h1_tn : (BitVec.ofInt 32 (dm1 : Int)).toNat = dm1 := by
    rw [BitVec.toNat_ofInt, show ((2 ^ 32 : Nat) : Int) = 4294967296 from rfl,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  rw [h1_tn, show (BitVec.ofInt 32 (BitVec.ofInt 32 256).toInt).toNat = 256 from rfl]
  by_cases hlt256 : dm1 < 256
  · rw [cmpOrd_lt_true (by omega : (dm1 : Int) < ((256 : Nat) : Int))]
    simp only [eq_self, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => absurd (by decide : (1 : BV32) ≠ 0) hc⟩
    obtain ⟨hrv_m, hlt30⟩ := hdc_at dm1 (by omega)
    refine vcExprR_arr_elem (baseOff := 0) (idx := dm1) (el := dcEl) (elemSz := 1) rfl hsz_el (by decide) hm_dc
      (by omega) (by omega) (vcExprR_var_global_array hdc_none rfl hlu_dc ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var hlook rfl Val.noConfusion ⟨rfl, rfl, rfl, .u32, _, rfl, by simp [IntKind.signed, hdm1_tn]⟩) hrv_m ?_
    simp only [hlt256, ↓reduceIte] at hk; exact hk hlt30
  · rw [cmpOrd_lt_false (by omega : ¬ (dm1 : Int) < ((256 : Nat) : Int))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    obtain ⟨hrv_m, hlt30⟩ := hdc_at (256 + dm1 / 128) (by omega)
    refine vcExprR_arr_elem (baseOff := 0) (idx := 256 + dm1 / 128) (el := dcEl) (elemSz := 1) rfl hsz_el (by decide)
      hm_dc (by omega) (by omega) (vcExprR_var_global_array hdc_none rfl hlu_dc ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_ hrv_m ?_
    · rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk]
      refine vcR_var hlook rfl Val.noConfusion ?_; rw [vcExprR_lit_mk]; unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
      rw [show IntKind.u32.promote = .u32 from rfl]
      simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
        Bool.false_eq_true, ↓reduceIte, show (BitVec.ofInt IntKind.i32.bits 7).toInt = 7 from rfl,
        show (7 : Int).toNat = 7 from rfl]
      refine ⟨⟨by decide, by decide⟩, ?_⟩
      dsimp only [CTy.intKind?, CTy.unqual]
      rw [usualArith_i32_u32]; refine ⟨fun hc => Bool.noConfusion hc, trivial, trivial, trivial, .u32, _, rfl, ?_⟩
      simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte, IntKind.bits]
      simp only [hdm1_tn]
      have hshr : (BitVec.ofInt 32 (dm1 : Int) >>> 7).toNat = dm1 / 128 := by
        have hb : BitVec.ofInt 32 (dm1 : Int) = BitVec.ofNat 32 dm1 := BitVec.eq_of_toNat_eq (h1_tn.trans hdm1_tn.symm)
        rw [hb, BitVec.toNat_ushiftRight, hdm1_tn, Nat.shiftRight_eq_div_pow]
      have hsum : BitVec.ofInt 32 256 + BitVec.ofInt 32 ((dm1 / 128 : Nat) : Int) =
          BitVec.ofNat 32 (256 + dm1 / 128) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h256 : (BitVec.ofInt 32 256).toNat = 256 := rfl
        have hq : (BitVec.ofInt 32 ((dm1 / 128 : Nat) : Int)).toNat = dm1 / 128 := by
          rw [BitVec.toNat_ofInt, show ((2 ^ 32 : Nat) : Int) = 4294967296 from rfl,
            Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
        rw [h256, hq]
      have hfin : (((BitVec.ofInt 32 (if IntKind.i32.signed = true then (BitVec.ofInt 32 256).toInt
            else ((BitVec.ofInt 32 256).toNat : Int)) +
          BitVec.ofInt 32 (((BitVec.ofInt 32 (dm1 : Int)) >>> 7).toNat : Int)).toNat : Nat) : Int) =
          ((256 + dm1 / 128 : Nat) : Int) := by
        rw [show (if IntKind.i32.signed = true then (BitVec.ofInt 32 256).toInt
            else ((BitVec.ofInt 32 256).toNat : Int)) = 256 from rfl, hshr, hsum, bv32_tn_ofNat (by omega)]
      exact hfin
    · simp only [hlt256, ↓reduceIte] at hk; exact hk hlt30

private structure TallyMid (prog : Prog) (m m3 : Mem) (dw : DeflateWitness)
    (dist lc : BitVec 32) (symNext symEnd litBuf matches0 : Nat) (sblk0 sblk3 pblk0 pblk3 : Block) : Prop where
  hne : dw.stBid ≠ dw.pbufBid
  hsb0 : m.blocks dw.stBid = some sblk0
  hk0 : sblk0.kind = .heap
  hrw0 : sblk0.perm = .rw
  hsz0 : 5968 ≤ sblk0.size
  hba0 : sblk0.baseAddr.toNat % 8 = 0
  hp0 : m.blocks dw.pbufBid = some pblk0
  hpk0 : pblk0.kind = .heap
  hsb3 : m3.blocks dw.stBid = some sblk3
  hms3 : BlockMetaEq sblk0 sblk3
  hp3 : m3.blocks dw.pbufBid = some pblk3
  htbm03 : TwoBlkMut m m3 dw.stBid dw.pbufBid TrTallyStModByte (fun i => litBuf + symNext ≤ i ∧ i < litBuf + symNext + 3)
  hlb_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf
  hma0_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some matches0
  hma0_lt : matches0 < 2 ^ 32
  hsn_mod : symNext % 3 = 0
  hse_eq : symEnd = (litBuf - 1) * 3
  hlb_hi : litBuf ≤ 32768
  hse_lt32 : symEnd < 2 ^ 32
  hb0_3 : pblk3.bytes (litBuf + symNext) = .byte (UInt8.ofNat (dist.toNat % 256))
  hb1_3 : pblk3.bytes (litBuf + symNext + 1) = .byte (UInt8.ofNat (dist.toNat / 256))
  hb2_3 : pblk3.bytes (litBuf + symNext + 2) = .byte (UInt8.ofNat lc.toNat)
  hsn_rd3 : Sem.readVal prog.tags m3 dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (symNext + 3)))
  hse_rd0 : Sem.readVal prog.tags m dw.stBid 5904 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 symEnd))
  hma_rd3 : Sem.readVal prog.tags m3 dw.stBid 5928 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 matches0))
  hlt_rd3 : ∀ i < 286, Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
    some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (symNext / 3) i)))
  hdt_rd3 : ∀ i < 30, Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
    some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk0 litBuf (symNext / 3) i)))
  hfreqL_eq : ∀ i, symLtreeFreq pblk3 litBuf (symNext / 3) i = symLtreeFreq pblk0 litBuf (symNext / 3) i
  hfreqD_eq : ∀ i, symDtreeFreq pblk3 litBuf (symNext / 3) i = symDtreeFreq pblk0 litBuf (symNext / 3) i
  hdist_n : symDistAt pblk3 litBuf (symNext / 3) = dist.toNat
  hlc_n : symLcAt pblk3 litBuf (symNext / 3) = lc.toNat

private theorem deflateSymTreeInv_after_tally
    {prog : Prog} {m m3 mf : Mem} {dw : DeflateWitness} {dist lc : BitVec 32}
    {symNext symEnd litBuf matches0 : Nat} {sblk0 sblk3 pblk0 pblk3 : Block}
    (hm : TallyMid prog m m3 dw dist lc symNext symEnd litBuf matches0 sblk0 sblk3 pblk0 pblk3)
    (hsym_inv : DeflateSymTreeInv prog.tags m dw)
    (htbm : TwoBlkMut m mf dw.stBid dw.pbufBid TrTallyStModByte (fun i => litBuf + symNext ≤ i ∧ i < litBuf + symNext + 3))
    (hpf : mf.blocks dw.pbufBid = some pblk3)
    (hsn_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext)
    (hsn_mf : readNatField? prog.tags mf (.ptr dw.stBid 0) "internal_state" "sym_next" = some (symNext + 3))
    (hrnf_un : ∀ fld, fld ∉ (["sym_next", "matches", "dyn_ltree", "dyn_dtree"] : List String) →
      readNatField? prog.tags mf (.ptr dw.stBid 0) "internal_state" fld = readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hdist_le : dist.toNat ≤ 32768)
    (hlt'_rd : ∀ i < 286, Sem.readVal prog.tags mf dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk3 litBuf (symNext / 3 + 1) i))))
    (hdt'_rd : ∀ i < 30, Sem.readVal prog.tags mf dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk3 litBuf (symNext / 3 + 1) i)))) :
    DeflateSymTreeInv prog.tags mf dw := by
  obtain ⟨pblk_r, hp_r, _, hbytes_p⟩ := htbm.blk2Rel pblk0 hm.hp0; rw [hpf, Option.some.injEq] at hp_r; subst pblk_r
  rcases hsym_inv with ⟨lb0, sn0, ol0, sl0, pb0, hlb0, hsn0, hol0, hsl0, hpb0, hol_z, hsl_z, _, hdist_prev, _, _, hbl19⟩
  rw [hm.hlb_m, Option.some.injEq] at hlb0; subst lb0; rw [hsn_m, Option.some.injEq] at hsn0; subst sn0
  rw [hm.hp0, Option.some.injEq] at hpb0; subst pb0
  have hsn3_div : (symNext + 3) / 3 = symNext / 3 + 1 := by have := hm.hsn_mod; omega
  refine ⟨litBuf, symNext + 3, ol0, sl0, pblk3, (hrnf_un "lit_bufsize" (by decide)).trans hm.hlb_m, hsn_mf,
    (hrnf_un "opt_len" (by decide)).trans hol0, (hrnf_un "static_len" (by decide)).trans hsl0,
    hpf, hol_z, hsl_z, by have := hm.hsn_mod; omega, ?_,
    fun i hi => hsn3_div ▸ hlt'_rd i hi, fun i hi => hsn3_div ▸ hdt'_rd i hi, fun i hi => ?_⟩
  · intro k hk; rw [hsn3_div] at hk
    by_cases hkn : k < symNext / 3
    · rw [symDistAt_congr (hbytes_p _ (by omega)) (hbytes_p _ (by omega))]; exact hdist_prev k hkn
    · have hkeq : k = symNext / 3 := by omega
      subst hkeq; rw [hm.hdist_n]; exact hdist_le
  · rw [htbm.readVal1_nat_unchanged hm.hsb0 (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; exact trTally_not_mod (sz := 2) (by omega) hj)]; exact hbl19 i hi

private theorem deflateStateInvCore_after_tally
    {prog : Prog} {gEnv : Env} {m m3 mf : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {dist lc : BitVec 32} {symNext symEnd litBuf matches0 matches' : Nat} {sblk0 sblk3 pblk0 pblk3 : Block}
    (hm : TallyMid prog m m3 dw dist lc symNext symEnd litBuf matches0 sblk0 sblk3 pblk0 pblk3)
    (hcore : DeflateStateInvCore prog.tags gEnv m (.ptr sb soff) dw) (hsb_not : sb ∉ dw.ownedList)
    (hlvl0 : ∀ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl → lvl = 0 → dist = 0#32)
    (htbm : TwoBlkMut m mf dw.stBid dw.pbufBid TrTallyStModByte (fun i => litBuf + symNext ≤ i ∧ i < litBuf + symNext + 3))
    (hpf : mf.blocks dw.pbufBid = some pblk3)
    (hrf_un : ∀ fld, fld ∉ (["sym_next", "matches", "dyn_ltree", "dyn_dtree"] : List String) →
      readField? prog.tags mf (.ptr dw.stBid 0) "internal_state" fld = readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hrnf_un : ∀ fld, fld ∉ (["sym_next", "matches", "dyn_ltree", "dyn_dtree"] : List String) →
      readNatField? prog.tags mf (.ptr dw.stBid 0) "internal_state" fld = readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hrif_un : ∀ fld, fld ∉ (["sym_next", "matches", "dyn_ltree", "dyn_dtree"] : List String) →
      readIntField? prog.tags mf (.ptr dw.stBid 0) "internal_state" fld = readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hsn_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext)
    (hse_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some symEnd)
    (hsn_mf : readNatField? prog.tags mf (.ptr dw.stBid 0) "internal_state" "sym_next" = some (symNext + 3))
    (hma_mf : readNatField? prog.tags mf (.ptr dw.stBid 0) "internal_state" "matches" = some matches')
    (hma'_eq : dist = 0#32 → matches' = matches0) (hroom : symNext + 3 ≤ symEnd) (hdist_le : dist.toNat ≤ 32768)
    (hlt'_rd : ∀ i < 286, Sem.readVal prog.tags mf dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk3 litBuf (symNext / 3 + 1) i))))
    (hdt'_rd : ∀ i < 30, Sem.readVal prog.tags mf dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk3 litBuf (symNext / 3 + 1) i)))) :
    DeflateStateInvCore prog.tags gEnv mf (.ptr sb soff) dw := by
  obtain ⟨_, _, _, _, hal0⟩ :=
    let ⟨b, hb, r⟩ := hcore.2.1; (Option.some.inj (hm.hsb0.symm.trans hb) ▸ (⟨hb, r⟩ : m.blocks dw.stBid = some b ∧ _))
  obtain ⟨sblk', hsb', hmeta_s, _⟩ := htbm.blk1Rel sblk0 hm.hsb0
  obtain ⟨pblk_r, hp_r, hmeta_p, hbytes_p⟩ := htbm.blk2Rel pblk0 hm.hp0; rw [hpf, Option.some.injEq] at hp_r; subst pblk_r
  have hnd := hcore.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hsb_eq := htbm.otherEq sb (fun e => hsb_not (by simp [DeflateWitness.ownedList, e]))
    (fun e => hsb_not (by simp [DeflateWitness.ownedList, e]))
  have hwin_eq := htbm.otherEq dw.winBid (Ne.symm hnd.1.1) hnd.2.1.2.2
  have hprev_eq := htbm.otherEq dw.prevBid (Ne.symm hnd.1.2.1) hnd.2.2.1.2
  have hhead_eq := htbm.otherEq dw.headBid (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1
  have hrv_un : ∀ (off sz : Nat) (ty : CTy), sizeofTy prog.tags ty = sz → off < 2 ^ 63 →
      (∀ j < sz, ¬ TrTallyStModByte (off + j)) →
      Sem.readVal prog.tags mf dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off _ _ hsz hlt hdisj => htbm.readVal1_nat_unchanged hm.hsb0 hlt (fun j hj => hdisj j (hsz ▸ hj))
  rcases hcore with ⟨hnd0, _, hst_f, hza_f, hzf_f, hop_f, had_f, hstrm_f, hstat_f, hwrap_f,
    hgzhd_f, hcfg_f, hwin_f, hpbuf_f, hdesc_f, hheap_f, hlt573, hdt61, hbl39, hblc16, hdep573, hprev_chain, hsym_inv⟩
  have hsym_inv' := deflateSymTreeInv_after_tally hm hsym_inv htbm hpf hsn_m hsn_mf hrnf_un hdist_le hlt'_rd hdt'_rd
  refine ⟨hnd0, ⟨sblk', hsb', hmeta_s.2.2.2.1.trans hm.hk0, hmeta_s.2.2.1.trans hm.hrw0,
      hmeta_s.1.symm ▸ hm.hsz0, hmeta_s.2.1.symm ▸ hal0⟩,
    (readField?_congr_block prog.tags hsb_eq).trans hst_f, (readField?_congr_block prog.tags hsb_eq).trans hza_f,
    (readField?_congr_block prog.tags hsb_eq).trans hzf_f,
    let ⟨op, h1, h2⟩ := hop_f; ⟨op, (readField?_congr_block prog.tags hsb_eq).trans h1, h2⟩,
    let ⟨ad, h1⟩ := had_f; ⟨ad, (readNatField?_congr_block prog.tags hsb_eq).trans h1⟩,
    (hrf_un "strm" (by decide)).trans hstrm_f,
    let ⟨st, h1, h2⟩ := hstat_f; ⟨st, (hrif_un "status" (by decide)).trans h1, h2⟩,
    let ⟨wr, h1, h2, h3, h4⟩ := hwrap_f;
      ⟨wr, (hrif_un "wrap" (by decide)).trans h1, h2, h3, fun h => (hrif_un "status" (by decide)).trans (h4 h)⟩,
    let ⟨gz, h1, h2⟩ := hgzhd_f; ⟨gz, (hrf_un "gzhead" (by decide)).trans h1, h2⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsym_inv'⟩
  · rcases hcfg_f with ⟨g1, g2, g3, g4, g5, f1, f2, f3, f4, f5, rest⟩
    exact ⟨g1, g2, g3, g4, g5, (hrnf_un "gzindex" (by decide)).trans f1, (hrnf_un "method" (by decide)).trans f2,
      f3, (hrif_un "last_flush" (by decide)).trans f4, (hrif_un "level" (by decide)).trans f5,
      rest.1, rest.2.1, (hrif_un "strategy" (by decide)).trans rest.2.2.1, rest.2.2.2⟩
  · rcases hwin_f with ⟨wb, ws, wm, wz, hw1, hw2, hw3, hw4, hb1', hb2', hb3', hb4', hb5',
      hwp, hwb, hpp, hpb_prev, hpba, hpnp, hhash_w, hstr⟩
    refine ⟨wb, ws, wm, wz, (hrnf_un "w_bits" (by decide)).trans hw1, (hrnf_un "w_size" (by decide)).trans hw2,
      (hrnf_un "w_mask" (by decide)).trans hw3, (hrnf_un "window_size" (by decide)).trans hw4,
      hb1', hb2', hb3', hb4', hb5', (hrf_un "window" (by decide)).trans hwp,
      let ⟨b, hb, r⟩ := hwb; ⟨b, hwin_eq.trans hb, r⟩, (hrf_un "prev" (by decide)).trans hpp,
      let ⟨b, hb, r⟩ := hpb_prev; ⟨b, hprev_eq.trans hb, r⟩, fun blk hb => hpba blk (hprev_eq ▸ hb),
      NonPtrBytes.congr_block hprev_eq hpnp, ?_, ?_⟩
    · rcases hhash_w with ⟨ih, hb, hs, hmk, hsh, hbl, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f13, f14, f15, f16, f17, f18, f18a, f19⟩
      exact ⟨ih, hb, hs, hmk, hsh, hbl, (hrnf_un "ins_h" (by decide)).trans f1, (hrnf_un "hash_bits" (by decide)).trans f2,
        (hrnf_un "hash_size" (by decide)).trans f3, (hrnf_un "hash_mask" (by decide)).trans f4,
        (hrnf_un "hash_shift" (by decide)).trans f5, g1, g2, g3, g4, g5, g6, g7,
        (hrf_un "head" (by decide)).trans f13, hhead_eq.trans f14, f15, f16, f17, f18, f18a,
        fun i hi => let ⟨hv, hrv, hlt⟩ := f19 i hi; ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhead_eq _ _).trans hrv, hlt⟩⟩
    · rcases hstr with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wbl,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, qblk, qbytes⟩
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wbl,
        (hrif_un "block_start" (by decide)).trans q1, (hrnf_un "match_length" (by decide)).trans q2,
        (hrnf_un "prev_match" (by decide)).trans q3, (hrif_un "match_available" (by decide)).trans q4,
        (hrnf_un "strstart" (by decide)).trans q5, (hrnf_un "match_start" (by decide)).trans q6,
        (hrnf_un "lookahead" (by decide)).trans q7, (hrnf_un "prev_length" (by decide)).trans q8,
        (hrnf_un "max_chain_length" (by decide)).trans q9, (hrnf_un "max_lazy_match" (by decide)).trans q10,
        (hrnf_un "good_match" (by decide)).trans q11, (hrif_un "nice_match" (by decide)).trans q12,
        (hrnf_un "insert" (by decide)).trans q13, (hrif_un "slid" (by decide)).trans q14,
        (hrnf_un "high_water" (by decide)).trans q15, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwin_eq.trans qblk, qbytes⟩
  · rcases hpbuf_f with ⟨lb, pbs, poo, pend, sn, se, ol, sl, _, bb, bv, bu, pb,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, _, r12, r13, r14,
      k1, k2, k3, k4, _, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, hpend_b, hsym_b⟩
    rw [hm.hlb_m, Option.some.injEq] at r1; subst lb; rw [hsn_m, Option.some.injEq] at r7; subst sn
    rw [hse_m, Option.some.injEq] at r8; subst se; rw [hm.hp0, Option.some.injEq] at pb1; subst pb
    refine ⟨litBuf, pbs, poo, pend, symNext + 3, symEnd, ol, sl, matches', bb, bv, bu, pblk3,
      (hrnf_un "lit_bufsize" (by decide)).trans hm.hlb_m, (hrnf_un "pending_buf_size" (by decide)).trans r2,
      (hrf_un "pending_buf" (by decide)).trans r3, (hrf_un "pending_out" (by decide)).trans r4,
      (hrnf_un "pending" (by decide)).trans r5, (hrf_un "sym_buf" (by decide)).trans r6,
      hsn_mf, (hrnf_un "sym_end" (by decide)).trans hse_m, (hrnf_un "opt_len" (by decide)).trans r9,
      (hrnf_un "static_len" (by decide)).trans r10, hma_mf, (hrnf_un "bi_buf" (by decide)).trans r12,
      (hrif_un "bi_valid" (by decide)).trans r13, (hrif_un "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, hroom, k6, k7, k8, k9, k10, k11, k12,
      hpf, hmeta_p.2.2.2.1.trans pb2, hmeta_p.2.2.1.trans pb3, hmeta_p.1.symm ▸ pb4, hmeta_p.2.1.symm ▸ pb5, ?_, ?_⟩
    · intro j hj
      by_cases hov : litBuf + symNext ≤ poo + j ∧ poo + j < litBuf + symNext + 3
      · rcases (by omega : poo + j = litBuf + symNext ∨ poo + j = litBuf + symNext + 1 ∨ poo + j = litBuf + symNext + 2) with he | he | he
        · exact ⟨_, he ▸ hm.hb0_3⟩
        · exact ⟨_, he ▸ hm.hb1_3⟩
        · exact ⟨_, he ▸ hm.hb2_3⟩
      · rw [hbytes_p (poo + j) hov]; exact hpend_b j hj
    · intro j hj
      by_cases hj_old : j < symNext
      · rw [hbytes_p (litBuf + j) (by omega)]; exact hsym_b j hj_old
      · rcases (by omega : litBuf + j = litBuf + symNext ∨ litBuf + j = litBuf + symNext + 1 ∨ litBuf + j = litBuf + symNext + 2) with he | he | he
        · exact ⟨_, he ▸ hm.hb0_3⟩
        · exact ⟨_, he ▸ hm.hb1_3⟩
        · exact ⟨_, he ▸ hm.hb2_3⟩
  · rcases hdesc_f with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    have hrd8 : ∀ off : Nat, 2904 ≤ off → off + 8 ≤ 2976 → ∀ ty, sizeofTy prog.tags ty = 8 →
        Sem.readVal prog.tags mf dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
      fun off _ _ ty hsz => hrv_un off 8 ty hsz (by omega) (fun _ hj => trTally_not_mod (by omega) hj)
    exact ⟨b1, b2, b3, g1, g2, g3, (hrd8 2904 (by decide) (by decide) _ (sizeofTy_ptr _ _)).trans d1,
      (hrd8 2920 (by decide) (by decide) _ (sizeofTy_ptr _ _)).trans d2,
      (hrd8 2928 (by decide) (by decide) _ (sizeofTy_ptr _ _)).trans d3,
      (hrd8 2944 (by decide) (by decide) _ (sizeofTy_ptr _ _)).trans d4,
      (hrd8 2952 (by decide) (by decide) _ (sizeofTy_ptr _ _)).trans d5,
      (hrd8 2968 (by decide) (by decide) _ (sizeofTy_ptr _ _)).trans d6⟩
  · rcases hheap_f with ⟨lmc, dmc, blmc, hl, hmx, d1, d2, d3, d4, d5, rest⟩
    have hrd4 : ∀ off : Nat, 2904 ≤ off → off + 4 ≤ 2976 →
        Sem.readVal prog.tags mf dw.stBid (Int64.ofNat off) (.int .i32) = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.int .i32) :=
      fun off _ _ => hrv_un off 4 _ (sizeofTy_int _ .i32) (by omega) (fun _ hj => trTally_not_mod (by omega) hj)
    exact ⟨lmc, dmc, blmc, hl, hmx, (hrd4 2912 (by decide) (by decide)).trans d1,
      (hrd4 2936 (by decide) (by decide)).trans d2, (hrd4 2960 (by decide) (by decide)).trans d3,
      (hrif_un "heap_len" (by decide)).trans d4, (hrif_un "heap_max" (by decide)).trans d5, rest⟩
  · intro i hi; obtain ⟨fc0, dl0, hfc0, hdl0⟩ := hlt573 i hi
    have hdl' := (hrv_un (212 + 4 * i + 2) 2 _ (sizeofTy_int _ .u16) (by omega)
      (fun _ hj => trTally_dl_not_mod (Or.inl rfl) hi hj)).trans hdl0
    by_cases hi286 : i < 286
    · exact ⟨_, dl0, hlt'_rd i hi286, hdl'⟩
    · exact ⟨fc0, dl0, (hrv_un (212 + 4 * i) 2 _ (sizeofTy_int _ .u16) (by omega)
        (fun _ hj => trTally_not_mod (by omega) hj)).trans hfc0, hdl'⟩
  · intro i hi; obtain ⟨fc0, dl0, hfc0, hdl0⟩ := hdt61 i hi
    have hdl' := (hrv_un (2504 + 4 * i + 2) 2 _ (sizeofTy_int _ .u16) (by omega)
      (fun _ hj => trTally_dl_not_mod (Or.inr rfl) (by omega) hj)).trans hdl0
    by_cases hi30 : i < 30
    · exact ⟨_, dl0, hdt'_rd i hi30, hdl'⟩
    · exact ⟨fc0, dl0, (hrv_un (2504 + 4 * i) 2 _ (sizeofTy_int _ .u16) (by omega)
        (fun _ hj => trTally_not_mod (by omega) hj)).trans hfc0, hdl'⟩
  · intro i hi; obtain ⟨fc0, dl0, hfc0, hdl0⟩ := hbl39 i hi
    exact ⟨fc0, dl0,
      (hrv_un (2748 + 4 * i) 2 _ (sizeofTy_int _ .u16) (by omega) (fun _ hj => trTally_not_mod (by omega) hj)).trans hfc0,
      (hrv_un (2748 + 4 * i + 2) 2 _ (sizeofTy_int _ .u16) (by omega) (fun _ hj => trTally_not_mod (by omega) hj)).trans hdl0⟩
  · intro i hi; obtain ⟨bv, hbv⟩ := hblc16 i hi
    exact ⟨bv, (hrv_un (2976 + 2 * i) 2 _ (sizeofTy_int _ .u16) (by omega) (fun _ hj => trTally_not_mod (by omega) hj)).trans hbv⟩
  · intro i hi; obtain ⟨bv, hbv⟩ := hdep573 i hi
    exact ⟨bv, (hrv_un (5308 + i) 1 _ (sizeofTy_int _ .u8) (by omega) (fun _ hj => trTally_not_mod (by omega) hj)).trans hbv⟩
  · intro lvl mt ws hs ss ins flvl fmt fws fhs fss fins
    rw [hrif_un "level" (by decide)] at flvl; rw [hrnf_un "insert" (by decide)] at fins
    rw [hrnf_un "w_size" (by decide)] at fws; rw [hrnf_un "hash_size" (by decide)] at fhs
    rw [hrnf_un "strstart" (by decide)] at fss; rw [hma_mf, Option.some.injEq] at fmt; subst mt
    obtain ⟨hvpc1, hvpc2⟩ := hprev_chain lvl matches0 ws hs ss ins flvl hm.hma0_m fws fhs fss fins
    by_cases hd0 : dist = 0#32
    · rw [hma'_eq hd0]
      exact ⟨fun ho => (hvpc1 ho).congr_blocks hhead_eq hprev_eq,
        fun ha => (hvpc2 ha).congr_blocks hhead_eq hprev_eq⟩
    · have hlvl_ne0 : lvl ≠ 0 := fun hl0 => hd0 (hlvl0 lvl flvl hl0)
      exact ⟨fun _ => (hvpc1 (Or.inl hlvl_ne0)).congr_blocks hhead_eq hprev_eq, fun ⟨hl0, _⟩ => False.elim (hlvl_ne0 hl0)⟩

private theorem trTally_finish_tail
    {prog : Prog} {gEnv : Env} {m0 m m3 mf : Mem} {os0 os : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {k : ContPost} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {dist lc : BitVec 32} {symNext symEnd litBuf matches0 matches' : Nat}
    {sblk0 sblk3 pblk0 pblk3 : Block} {P : Nat → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) (hsb_not : sb ∉ dw.ownedList)
    (hlvl0 : ∀ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl → lvl = 0 → dist = 0#32)
    (hsn_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext)
    (hse_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some symEnd)
    (hroom : symNext + 3 ≤ symEnd) (hdist_le : dist.toNat ≤ 32768)
    (hm : TallyMid prog m m3 dw dist lc symNext symEnd litBuf matches0 sblk0 sblk3 pblk0 pblk3)
    (hbm3f : BlkMut m3 mf dw.stBid P) (hP_sub : ∀ i, P i → TrTallyStModByte i ∧ ¬ (5900 ≤ i ∧ i < 5904))
    (hma'_lt : matches' < 2 ^ 32)
    (hma'_rd : Sem.readVal prog.tags mf dw.stBid 5928 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 matches')))
    (hma'_eq : dist = 0#32 → matches' = matches0)
    (hlt'_rd : ∀ i < 286, Sem.readVal prog.tags mf dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk3 litBuf (symNext / 3 + 1) i))))
    (hdt'_rd : ∀ i < 30, Sem.readVal prog.tags mf dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk3 litBuf (symNext / 3 + 1) i))))
    (hlook_s : r.lookup "s" = some (.ptr dw.stBid 0, sPtrCTy))
    (hk_ret : k.onReturn = fun rv m1 os1 =>
      FrozenTrTallyPost prog gEnv m0 os0 m os [.ptr dw.stBid 0, .int .u32 dist, .int .u32 lc] rv m1 os1) :
    vcStmtGen true prog cfg contracts baseEnv (.int .i32) k
      { regs := r, stack := [], mem := mf, os := os }
      (.returnStmt (some (.paren (.binary .eq (.arrow (.var "s") "sym_next") (.arrow (.var "s") "sym_end"))))) := by
  have hok := internalStateLayoutOK_of_init h; have hcomp := internalStateSchemaComplete_of_init h
  have htbm : TwoBlkMut m mf dw.stBid dw.pbufBid TrTallyStModByte (fun i => litBuf + symNext ≤ i ∧ i < litBuf + symNext + 3) :=
    (hm.htbm03.trans (TwoBlkMut.of_blkMut1 hm.hne hbm3f)).mono
      (fun i hi => hi.elim id (fun hp => (hP_sub i hp).1)) (fun _ hi => hi.elim id False.elim)
  have hpf : mf.blocks dw.pbufBid = some pblk3 := (hbm3f.otherEq dw.pbufBid hm.hne.symm).trans hm.hp3
  have hsn_rdf : Sem.readVal prog.tags mf dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (symNext + 3))) := by
    rw [hbm3f.readVal_unchanged hm.hsb3 (fun j hj => by
      rw [sizeofTy_int] at hj; rw [show (5900 : Int64).toInt.toNat = 5900 from rfl]
      exact fun hp => (hP_sub _ hp).2 ⟨by omega, by dsimp [IntKind.bytes, IntKind.bits] at hj; omega⟩)]; exact hm.hsn_rd3
  have hse_rdf : Sem.readVal prog.tags mf dw.stBid 5904 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 symEnd)) := by
    rw [htbm.readVal1_unchanged hm.hsb0 (fun j hj => by
      rw [sizeofTy_int] at hj; rw [show (5904 : Int64).toInt.toNat = 5904 from rfl]
      dsimp [IntKind.bytes, IntKind.bits] at hj; exact trTally_not_mod (sz := 4) (by omega) hj)]; exact hm.hse_rd0
  have hrf_un : ∀ fld, fld ∉ (["sym_next", "matches", "dyn_ltree", "dyn_dtree"] : List String) →
      readField? prog.tags mf (.ptr dw.stBid 0) "internal_state" fld = readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => htbm.readField?1_unchanged hok hcomp hm.hsb0 (fun fd hfd hnm j hj => trTally_untouched_field_disjoint hfd hnm hnf hj)
  have hrnf_un : ∀ fld, fld ∉ (["sym_next", "matches", "dyn_ltree", "dyn_dtree"] : List String) →
      readNatField? prog.tags mf (.ptr dw.stBid 0) "internal_state" fld = readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf; unfold readNatField?; rw [hrf_un fld hnf]
  have hrif_un : ∀ fld, fld ∉ (["sym_next", "matches", "dyn_ltree", "dyn_dtree"] : List String) →
      readIntField? prog.tags mf (.ptr dw.stBid 0) "internal_state" fld = readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf; unfold readIntField?; rw [hrf_un fld hnf]
  have hsn_mf : readNatField? prog.tags mf (.ptr dw.stBid 0) "internal_state" "sym_next" = some (symNext + 3) := by
    have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem fd_sym_next).1
    change fieldLayout? prog.tags (.structTy "internal_state") "sym_next" = _ at hfl
    unfold readNatField? readField?; rw [hfl]; dsimp only [bind, Option.bind]
    have hrd_t : Sem.readVal prog.tags mf dw.stBid 5900 (.typedef "uInt" (.int .u32)) =
        some (.int .u32 (BitVec.ofNat 32 (symNext + 3))) := by simpa [Sem.readVal, CTy.unqual] using hsn_rdf
    rw [show Int64.ofInt ((0 : Int64).toInt + (5900 : Nat)) = (5900 : Int64) from rfl, hrd_t]
    have := hm.hse_lt32; simp [IntKind.signed, bv32_tn_ofNat (by omega : symNext + 3 < 2 ^ 32)]
  have hma_mf : readNatField? prog.tags mf (.ptr dw.stBid 0) "internal_state" "matches" = some matches' := by
    have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem fd_matches).1
    change fieldLayout? prog.tags (.structTy "internal_state") "matches" = _ at hfl
    unfold readNatField? readField?; rw [hfl]; dsimp only [bind, Option.bind]
    have hrd_t : Sem.readVal prog.tags mf dw.stBid 5928 (.typedef "uInt" (.int .u32)) =
        some (.int .u32 (BitVec.ofNat 32 matches')) := by simpa [Sem.readVal, CTy.unqual] using hma'_rd
    rw [show Int64.ofInt ((0 : Int64).toInt + (5928 : Nat)) = (5928 : Int64) from rfl, hrd_t]
    simp [IntKind.signed, bv32_tn_ofNat hma'_lt]
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hprev_eq := htbm.otherEq dw.prevBid (Ne.symm hnd.1.2.1) hnd.2.2.1.2
  have hhead_eq := htbm.otherEq dw.headBid (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1
  have hinv_mf : DeflateStateInv prog.tags gEnv mf (.ptr sb soff) dw := by
    rcases hinv with ⟨hcore, ⟨hbi, hgz, hmatch⟩, hhash, hidle⟩
    refine ⟨deflateStateInvCore_after_tally hm hcore hsb_not hlvl0 htbm hpf hrf_un hrnf_un hrif_un
        hsn_m hse_m hsn_mf hma_mf hma'_eq hroom hdist_le hlt'_rd hdt'_rd,
      ⟨fun st bv f1 f2 => hbi st bv ((hrif_un "status" (by decide)).symm.trans f1) ((hrif_un "bi_valid" (by decide)).symm.trans f2),
      fun f1 st f2 => hgz ((hrf_un "gzhead" (by decide)).symm.trans f1) st ((hrif_un "status" (by decide)).symm.trans f2),
      fun ml ma lk lv sg lf bs_v ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9 =>
        hmatch ml ma lk lv sg lf bs_v ss ins
          ((hrnf_un "match_length" (by decide)).symm.trans f1) ((hrif_un "match_available" (by decide)).symm.trans f2)
          ((hrnf_un "lookahead" (by decide)).symm.trans f3) ((hrif_un "level" (by decide)).symm.trans f4)
          ((hrif_un "strategy" (by decide)).symm.trans f5) ((hrif_un "last_flush" (by decide)).symm.trans f6)
          ((hrif_un "block_start" (by decide)).symm.trans f7) ((hrnf_un "strstart" (by decide)).symm.trans f8)
          ((hrnf_un "insert" (by decide)).symm.trans f9)⟩, ?_,
      fun lk lv lf bs_v ss f1 f2 f3 f4 f5 =>
        hidle lk lv lf bs_v ss ((hrnf_un "lookahead" (by decide)).symm.trans f1)
          ((hrif_un "level" (by decide)).symm.trans f2) ((hrif_un "last_flush" (by decide)).symm.trans f3)
          ((hrif_un "block_start" (by decide)).symm.trans f4) ((hrnf_un "strstart" (by decide)).symm.trans f5)⟩
    refine ⟨?_, ?_⟩
    · intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
      rw [hrif_un "level" (by decide)] at f1; rw [hrnf_un "hash_size" (by decide)] at f3
      rw [hrnf_un "w_size" (by decide)] at f4; rw [hrnf_un "strstart" (by decide)] at f5
      rw [hrnf_un "insert" (by decide)] at f6; rw [hma_mf, Option.some.injEq] at f2; subst mt
      obtain ⟨hh1, hh2⟩ := hhash.1 lv matches0 hs ws ss ins f1 hm.hma0_m f3 f4 f5 f6
      by_cases hd0 : dist = 0#32
      · rw [hma'_eq hd0]
        exact ⟨fun ho i hi => let ⟨hv, hrv, hlt⟩ := hh1 ho i hi
          ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhead_eq _ _).trans hrv, hlt⟩, fun ha => (hh2 ha).congr_blocks hhead_eq hprev_eq⟩
      · have hlvl_ne0 : lv ≠ 0 := fun hl0 => hd0 (hlvl0 lv f1 hl0)
        exact ⟨fun _ i hi => let ⟨hv, hrv, hlt⟩ := hh1 (Or.inl hlvl_ne0) i hi
          ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhead_eq _ _).trans hrv, hlt⟩, fun ⟨hl0, _⟩ => False.elim (hlvl_ne0 hl0)⟩
    · intro lv mt hs ws ss lk f1 f2 f3 f4 f5 f6
      rw [hrif_un "level" (by decide)] at f1; rw [hrnf_un "hash_size" (by decide)] at f3
      rw [hrnf_un "w_size" (by decide)] at f4; rw [hrnf_un "strstart" (by decide)] at f5
      rw [hrnf_un "lookahead" (by decide)] at f6; rw [hma_mf, Option.some.injEq] at f2; subst mt
      obtain ⟨hh1, hh2⟩ := hhash.2 lv matches0 hs ws ss lk f1 hm.hma0_m f3 f4 f5 f6
      by_cases hd0 : dist = 0#32
      · rw [hma'_eq hd0]
        exact ⟨fun ho i hi => let ⟨hv, hrv, hlt⟩ := hh1 ho i hi
          ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhead_eq _ _).trans hrv, hlt⟩,
          fun ha i hi => let ⟨hv, hrv, hlt⟩ := hh2 ha i hi
          ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhead_eq _ _).trans hrv, hlt⟩⟩
      · have hlvl_ne0 : lv ≠ 0 := fun hl0 => hd0 (hlvl0 lv f1 hl0)
        exact ⟨fun _ i hi => let ⟨hv, hrv, hlt⟩ := hh1 (Or.inl hlvl_ne0) i hi
          ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhead_eq _ _).trans hrv, hlt⟩, fun ⟨hl0, _⟩ => False.elim (hlvl_ne0 hl0)⟩
  obtain ⟨sblk', hsb', _, _⟩ := htbm.blk1Rel sblk0 hm.hsb0
  rw [vcStmtGen_returnStmt_some_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_stField_read h.prog_tags_eq hlook_s hsb' fd_sym_next
    (by intro _ _ hc; cases hc) rfl (by simpa [Sem.readVal, CTy.unqual] using hsn_rdf) ?_
  dsimp only [fd_sym_next, CTy.decay]
  refine vcExprR_stField_read h.prog_tags_eq hlook_s hsb' fd_sym_end
    (by intro _ _ hc; cases hc) rfl (by simpa [Sem.readVal, CTy.unqual] using hse_rdf) ?_
  dsimp only [fd_sym_end, CTy.decay, CTy.isVoid, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold vcBinary vcIntBinOp; dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, valIntNum]
  rw [usualArith_u32_u32]; refine ⟨trivial, ?_⟩; rw [vcCast_int_self]
  simp only [SymState.exitFn_of_stack_nil, hk_ret]; have hse_lt := hm.hse_lt32
  dsimp only [IntKind.bits, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte,
    bv32_tn_ofNat (by omega : symNext + 3 < 2 ^ 32), bv32_tn_ofNat hse_lt,
    bv32_ofInt_natCast_toNat (by omega : symNext + 3 < 2 ^ 32), bv32_ofInt_natCast_toNat hse_lt]
  let retBv : BitVec 32 := if Sem.cmpOrd .eq ((symNext + 3 : Nat) : Int) (symEnd : Int) then 1 else 0
  have hret_01 : retBv.toInt = 0 ∨ retBv.toInt = 1 := by
    dsimp only [retBv]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hret_room : retBv.toInt = 0 → symNext + 6 ≤ symEnd := by
    intro hr0
    have hne_se : symNext + 3 ≠ symEnd := fun heq => by
      dsimp only [retBv] at hr0; rw [cmpOrd_eq_true (by omega)] at hr0; cases hr0
    have := hm.hsn_mod; have := hm.hse_eq; omega
  exact ⟨⟨rfl, htbm.libGlobalsOk hm.hsb0 hm.hk0 hm.hp0 hm.hpk0 hlib,
      .ptr dw.stBid 0, dist, lc, .ptr sb soff, dw, symNext, symEnd, retBv,
      rfl, rfl, rfl, hret_01, hinv, hinv_mf, hsn_m, hse_m, hsn_mf, hret_room,
      fun fld hnf => hrf_un fld (fun hmem => hnf (by simp at hmem ⊢; rcases hmem with rfl | rfl | rfl | rfl <;> simp)),
      htbm.to_framePreserved, htbm.to_stackPostPreserved hm.hsb0 hm.hk0 hm.hp0 hm.hpk0, htbm.to_noHeapLeak hm.hsb0 hm.hp0⟩,
    dw, rfl, htbm.to_localEffect hm.hsb0 hm.hp0⟩

/-! ## 4. `_tr_tally` (`Zlib/Code/trees.c.lean:518–531`) & `trTallySpec` -/

private def trTallyAnn : AnnStmt := annotateCStmt {} treesTU_fn__tr_tally.body
private theorem trTallyAnn_erase : trTallyAnn.erase = treesTU_fn__tr_tally.body :=
  erase_annotateCStmt {} treesTU_fn__tr_tally.body

private theorem trTally_push3_vc
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {kBlk : ContPost} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {dist lc : BitVec 32} {symNext symEnd : Nat} {hd4 : AnnStmt} {tl4 : List AnnStmt}
    (h : InitLibzAllProps prog gEnv m0 os0) (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hsn_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext)
    (hse_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some symEnd)
    (hroom : symNext + 3 ≤ symEnd) (hlc_lt : lc.toNat < 256) (hdist_le : dist.toNat ≤ 32768)
    (hk : ∀ m3 litBuf matches0 sblk0 sblk3 pblk0 pblk3,
      TallyMid prog m m3 dw dist lc symNext symEnd litBuf matches0 sblk0 sblk3 pblk0 pblk3 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) kBlk
        { regs := [("lc", .int .u32 lc, .int .u32), ("dist", .int .u32 dist, .int .u32),
                   ("s", .ptr dw.stBid 0, sPtrCTy)], stack := [], mem := m3, os := os } (hd4 :: tl4)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) kBlk
      { regs := [("lc", .int .u32 lc, .int .u32), ("dist", .int .u32 dist, .int .u32),
                 ("s", .ptr dw.stBid 0, sPtrCTy)], stack := [], mem := m, os := os }
      (.expr (.assign .eq (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.arrow (.var "s") "sym_next")))
         (.cast (.typedef "uch" (.int .u8)) (.var "dist"))) ::
       .expr (.assign .eq (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.arrow (.var "s") "sym_next")))
         (.cast (.typedef "uch" (.int .u8)) (.paren (.binary .shr (.var "dist") (.lit 8 .i32 .none .dec none))))) ::
       .expr (.assign .eq (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.arrow (.var "s") "sym_next")))
         (.cast (.typedef "uch" (.int .u8)) (.var "lc"))) :: hd4 :: tl4) := by
  have hok := internalStateLayoutOK_of_init h; have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, _⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  rcases hinv.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf_f, _, _, _, _, _, _, _, _, hsym_inv⟩
  rcases hpbuf_f with ⟨litBuf, pbufSize, _, _, sn0, se0, _, _, matches0, _, _, _, pblk0,
     hlb_m, _, _, _, _, hsymBuf_f, hsn0_m, hse0_m, _, _, hma0_m, _, _, _,
     hlb_lo, hlb_hi, hpbsz_eq, hse_eq, _, _, _, _, _, _, _, _, hp0, hpk0, hprw0, hpsz0, _, _, _⟩
  rw [hsn_m, Option.some.injEq] at hsn0_m; subst sn0; rw [hse_m, Option.some.injEq] at hse0_m; subst se0
  rcases hsym_inv with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, _, _, hpb_s, _, _, hsn_mod, _, hlt_rd0, hdt_rd0, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [hsn_m, Option.some.injEq] at hsn_s; subst sn_s
  rw [hp0, Option.some.injEq] at hpb_s; subst pb_s
  have hsymBuf_rd0 : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by simpa using readVal_of_readField?_schema hok rfl fd_sym_buf hsymBuf_f
  obtain ⟨_, hsn_rd0_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_next rfl hsn_m
  have hsn_rd0 : Sem.readVal prog.tags m dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 symNext)) := by
    simpa [Sem.readVal, CTy.unqual] using hsn_rd0_t
  obtain ⟨hse_lt32, hse_rd0_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_end rfl hse_m
  have hse_rd0 : Sem.readVal prog.tags m dw.stBid 5904 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 symEnd)) := by
    simpa [Sem.readVal, CTy.unqual] using hse_rd0_t
  obtain ⟨hma0_lt, hma_rd0_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_matches rfl hma0_m
  have hma_rd0 : Sem.readVal prog.tags m dw.stBid 5928 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 matches0)) := by
    simpa [Sem.readVal, CTy.unqual] using hma_rd0_t
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  let u0 : BitVec 8 := BitVec.ofInt 8 (dist.toNat : Int)
  refine vcD_symBuf_push_byte (u := u0) h.prog_tags_eq hne rfl
    hsb0 hrw0 hsz0 hba0 hp0 hprw0 (by omega) (by omega) (by omega) hsymBuf_rd0 hsn_rd0
    (fun _ => by
      dsimp only; rw [vcExprR_cast_mk]; refine vcR_var_gen (x := "dist") (v := .int .u32 dist) (ty := .int .u32) rfl rfl List.not_mem_nil (by intro hc; cases hc) ?_
      exact vcCast_int_pure (k2 := .u8) rfl ⟨rfl, rfl, rfl, rfl⟩)
    (fun m1 pblk1 htbm01 hsn_rd1 hp1 hb0_1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk1, hsb1, hms1, _⟩ := htbm01.blk1Rel sblk0 hsb0
  obtain ⟨_, hp1_r, hmp1, _⟩ := htbm01.blk2Rel pblk0 hp0; rw [hp1, Option.some.injEq] at hp1_r; subst hp1_r
  have hsymBuf_rd1 : Sem.readVal prog.tags m1 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm01.readVal1_unchanged hsb0 (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rd0
  let u1 : BitVec 8 := BitVec.ofInt 8 ((dist >>> 8).toNat : Int)
  refine vcD_symBuf_push_byte (u := u1) h.prog_tags_eq hne rfl
    hsb1 (hms1.2.2.1.trans hrw0) (hms1.1.symm ▸ hsz0) (hms1.2.2.2.2.symm ▸ hba0)
    hp1 (hmp1.2.2.1.trans hprw0) (by rw [hmp1.1]; omega) (by omega) (by omega) hsymBuf_rd1 hsn_rd1
    (fun _ => by
      dsimp only; rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk]
      refine vcR_var_gen (x := "dist") (v := .int .u32 dist) (ty := .int .u32) rfl rfl List.not_mem_nil (by intro hc; cases hc) ?_; rw [vcExprR_lit_mk]; unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
      rw [show IntKind.u32.promote = .u32 from rfl]
      simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
        Bool.false_eq_true, ↓reduceIte, show (BitVec.ofInt IntKind.i32.bits 8).toInt = 8 from rfl,
        show (8 : Int).toNat = 8 from rfl]
      have hdist_id : BitVec.ofInt IntKind.u32.bits (dist.toNat : Int) = dist := bitVec_ofInt_toNat _ dist
      refine ⟨⟨by decide, by decide⟩, vcCast_int_pure (k2 := .u8) rfl ⟨trivial, trivial, trivial, ?_⟩⟩
      show Val.int .u8 (BitVec.ofInt IntKind.u8.bits
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (dist.toNat : Int) >>> 8))) = Val.int .u8 u1
      rw [hdist_id]; rfl)
    (fun m2 pblk2 htbm12 hsn_rd2 hp2 hb1_2 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have htbm02 := htbm01.trans htbm12
  obtain ⟨sblk2, hsb2, hms2, _⟩ := htbm02.blk1Rel sblk0 hsb0
  obtain ⟨_, hp2_r, hmp2, _⟩ := htbm02.blk2Rel pblk0 hp0; rw [hp2, Option.some.injEq] at hp2_r; subst hp2_r
  have hsymBuf_rd2 : Sem.readVal prog.tags m2 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm02.readVal1_unchanged hsb0 (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rd0
  let u2 : BitVec 8 := BitVec.ofInt 8 (lc.toNat : Int)
  refine vcD_symBuf_push_byte (u := u2) h.prog_tags_eq hne rfl
    hsb2 (hms2.2.2.1.trans hrw0) (hms2.1.symm ▸ hsz0) (hms2.2.2.2.2.symm ▸ hba0)
    hp2 (hmp2.2.2.1.trans hprw0) (by rw [hmp2.1]; omega) (by omega) (by omega) hsymBuf_rd2 hsn_rd2
    (fun _ => by
      dsimp only; rw [vcExprR_cast_mk]; refine vcR_var_gen (x := "lc") (v := .int .u32 lc) (ty := .int .u32) rfl rfl List.not_mem_nil (by intro hc; cases hc) ?_
      exact vcCast_int_pure (k2 := .u8) rfl ⟨rfl, rfl, rfl, rfl⟩)
    (fun m3 pblk3 htbm23 hsn_rd3 hp3 hb2_3 => ?_)
  dsimp only; have htbm03_raw := htbm02.trans htbm23
  have htbm03 : TwoBlkMut m m3 dw.stBid dw.pbufBid TrTallyStModByte (fun i => litBuf + symNext ≤ i ∧ i < litBuf + symNext + 3) :=
    htbm03_raw.mono
      (fun _ hi => by rcases hi with (h1 | h1) | h1 <;> exact Or.inr (Or.inr (Or.inl h1)))
      (fun _ hi => by rcases hi with (rfl | rfl) | rfl <;> omega)
  obtain ⟨sblk3, hsb3, hms3, _⟩ := htbm03.blk1Rel sblk0 hsb0
  have hu0_nat : u0.toNat = dist.toNat % 256 := by dsimp only [u0]; rw [BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast]
  have hu1_nat : u1.toNat = dist.toNat / 256 := by
    dsimp only [u1]; have hshr : (dist >>> 8).toNat = dist.toNat / 256 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hshr, bv8_ofInt_toNat_eq_toNat (by omega) (by omega), Int.toNat_natCast]
  have hu2_nat : u2.toNat = lc.toNat := by dsimp only [u2]; rw [bv8_ofInt_toNat_eq_toNat (by omega) (by omega), Int.toNat_natCast]
  obtain ⟨_, hp3_2, _, hbp23⟩ := htbm23.blk2Rel pblk2 hp2; rw [hp3, Option.some.injEq] at hp3_2; subst hp3_2
  obtain ⟨_, hp2_1, _, hbp12⟩ := htbm12.blk2Rel pblk1 hp1; rw [hp2, Option.some.injEq] at hp2_1; subst hp2_1
  obtain ⟨_, hp3_0, _, hbp03⟩ := htbm03.blk2Rel pblk0 hp0; rw [hp3, Option.some.injEq] at hp3_0; subst hp3_0
  have hb0_3 : pblk3.bytes (litBuf + symNext) = .byte (UInt8.ofNat (dist.toNat % 256)) := by
    rw [hbp23 _ (by omega), hbp12 _ (by omega), ← hu0_nat]; exact hb0_1
  have hb1_3 : pblk3.bytes (litBuf + symNext + 1) = .byte (UInt8.ofNat (dist.toNat / 256)) := by
    rw [hbp23 _ (by omega), ← hu1_nat]; exact hb1_2
  have hb2_3' : pblk3.bytes (litBuf + symNext + 2) = .byte (UInt8.ofNat lc.toNat) := hu2_nat ▸ hb2_3
  have hn_mul : 3 * (symNext / 3) = symNext := by omega
  have hraw_un : ∀ off sz (ty : CTy), sizeofTy prog.tags ty = sz → off < 2 ^ 63 → off + sz ≤ 5900 ∨ 5904 ≤ off →
      Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off _ _ hsz hlt ho => htbm03_raw.readVal1_nat_unchanged hsb0 hlt (fun j hj => by
      rw [hsz] at hj; rintro ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)
  exact hk m3 litBuf matches0 sblk0 sblk3 pblk0 pblk3
    ⟨hne, hsb0, hk0, hrw0, hsz0, hba0, hp0, hpk0, hsb3, hms3, hp3, htbm03,
     hlb_m, hma0_m, hma0_lt, hsn_mod, hse_eq, hlb_hi, hse_lt32, hb0_3, hb1_3, hb2_3', hsn_rd3, hse_rd0,
     (by simpa using (hraw_un 5928 4 (.int .u32) (sizeofTy_int _ .u32) (by decide) (by omega)).trans hma_rd0),
     fun i hi => (hraw_un (212 + 4 * i) 2 (.int .u16) (sizeofTy_int _ .u16) (by omega) (by omega)).trans (hlt_rd0 i hi),
     fun i hi => (hraw_un (2504 + 4 * i) 2 (.int .u16) (sizeofTy_int _ .u16) (by omega) (by omega)).trans (hdt_rd0 i hi),
     symLtreeFreq_congr (symNext / 3) (fun j hj => hbp03 (litBuf + j) (by omega)),
     symDtreeFreq_congr (symNext / 3) (fun j hj => hbp03 (litBuf + j) (by omega)),
     by unfold symDistAt; rw [hn_mul, hb0_3, hb1_3]; dsimp only
        rw [uint8_ofNat_toNat (Nat.mod_lt _ (by decide)), uint8_ofNat_toNat (by omega)]; omega,
     by unfold symLcAt; rw [hn_mul, hb2_3']; dsimp only; exact uint8_ofNat_toNat hlc_lt⟩

private theorem trTally_else_vc
    {prog : Prog} {gEnv : Env} {m0 m m3 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {kIf kBlk : ContPost} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {dist lc : BitVec 32} {symNext symEnd litBuf matches0 : Nat} {sblk0 sblk3 pblk0 pblk3 : Block}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) (hsb_not : sb ∉ dw.ownedList)
    (hlvl0 : ∀ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl → lvl = 0 → dist = 0#32)
    (hsn_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext)
    (hse_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some symEnd)
    (hroom : symNext + 3 ≤ symEnd) (hlc_lt : lc.toNat < 256) (hdist_le : dist.toNat ≤ 32768) (hd0 : dist ≠ 0#32)
    (hm : TallyMid prog m m3 dw dist lc symNext symEnd litBuf matches0 sblk0 sblk3 pblk0 pblk3)
    (hk_norm : ∀ s1, kIf.normal s1 = vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) kBlk s1
      [.returnStmt (some (.paren (.binary .eq (.arrow (.var "s") "sym_next") (.arrow (.var "s") "sym_end"))))])
    (hk_ret : kBlk.onReturn = fun rv m1 os1 =>
      FrozenTrTallyPost prog gEnv m0 os0 m os [.ptr dw.stBid 0, .int .u32 dist, .int .u32 lc] rv m1 os1) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kIf
      { regs := [("lc", .int .u32 lc, .int .u32), ("dist", .int .u32 dist, .int .u32),
                 ("s", .ptr dw.stBid 0, sPtrCTy)], stack := [], mem := m3, os := os }
      (.block
        [.expr (.incDec .postInc (.arrow (.var "s") "matches")),
         .expr (.incDec .postDec (.var "dist")),
         .expr (.incDec .postInc (.member (.member (.index (.arrow (.var "s") "dyn_ltree")
           (.binary .add (.binary .add (.index (.var "_length_code") (.var "lc")) (.lit 256 .i32 .none .dec none))
             (.lit 1 .i32 .none .dec none))) "fc") "freq")),
         .expr (.incDec .postInc (.member (.member (.index (.arrow (.var "s") "dyn_dtree")
           (.paren (.cond (.binary .lt (.paren (.var "dist")) (.lit 256 .i32 .none .dec none))
             (.index (.var "_dist_code") (.var "dist"))
             (.index (.var "_dist_code") (.binary .add (.lit 256 .i32 .none .dec none)
               (.paren (.binary .shr (.paren (.var "dist")) (.lit 7 .i32 .none .dec none)))))))) "fc") "freq"))]) := by
  have hd_pos : 1 ≤ dist.toNat := Nat.pos_of_ne_zero (fun hz => hd0 (BitVec.eq_of_toNat_eq hz))
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  let nSym := symNext / 3
  have hnSym_le : nSym ≤ 32766 := by have := hm.hse_eq; have := hm.hlb_hi; omega
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_stField_inc_u32 h.prog_tags_eq rfl hm.hsb3
    (hm.hms3.2.2.1.trans hm.hrw0) (hm.hms3.1.symm ▸ hm.hsz0) (hm.hms3.2.2.2.2.symm ▸ hm.hba0) hm.hma_rd3
    (fun m4 hbm34 hma_rd4 => ?_)
  dsimp only at hbm34 ⊢; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_dec_u32 rfl hd_pos ?_
  dsimp only [RegEnv.set]; simp only [String.reduceEq, beq_iff_eq, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk4, hsb4, hms4, _⟩ := hbm34.blkRel sblk3 hm.hsb3
  obtain ⟨b_lc, blk_lc, hlu_lc, hm0_lc, hro_lc, _, _, _, _, hrd_lc⟩ := h._length_code_prop
  have hlib4 := (hm.htbm03.trans (TwoBlkMut.of_blkMut1 hm.hne hbm34)).libGlobalsOk hm.hsb0 hm.hk0 hm.hp0 hm.hpk0 hlib
  have hm4_lc : m4.blocks b_lc = some blk_lc := libGlobals_ro_block_eq h hlib4 hm0_lc hro_lc
  obtain ⟨bv_lc, hrv_lc0, hbv_lc_eq, _⟩ := hrd_lc lc.toNat hlc_lt
  obtain ⟨h0_lc_z, hlt_lc_z⟩ := length_code_nonneg_lt lc.toNat hlc_lt
  let lcode := Zlib.Tables.treesH_vals__length_code[lc.toNat]!.toNat
  have hlcode_lt : lcode < 29 := by dsimp only [lcode]; omega
  have hbv_lc_nat : bv_lc.toNat = lcode := hbv_lc_eq ▸ bv8_ofInt_toNat_eq_toNat h0_lc_z (by omega)
  have hrv_lc_m4 : Sem.readVal prog.tags m4 b_lc (Int64.ofNat (0 + 1 * lc.toNat)) (.int .u8) = some (.int .u8 bv_lc) := by
    rw [Nat.zero_add, Nat.one_mul, readVal_eq_of_blocks_eq prog.tags (hm4_lc.trans hm0_lc.symm)]; exact hrv_lc0
  let lidx := lcode + 257
  have holdL_lt : symLtreeFreq pblk0 litBuf nSym lidx + 1 < 65536 := by have := symLtreeFreq_le pblk0 litBuf nSym lidx; omega
  have hlt_rd4_pre : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * lidx)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf nSym lidx))) := by
    rw [hbm34.readVal_nat_unchanged hm.hsb3 (by dsimp only [lidx]; omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits, lidx] at hj ⊢; omega)]
    exact hm.hlt_rd3 lidx (by dsimp only [lidx]; omega)
  refine vcD_ctData_inc_u16 (baseOff := 212) (idx := lidx) (foff := 0) (oldV := symLtreeFreq pblk0 litBuf nSym lidx)
    h.prog_tags_eq rfl hsz_ct hsb4 (hms4.2.2.1.trans (hm.hms3.2.2.1.trans hm.hrw0))
    (by rw [hms4.2.2.2.2, hm.hms3.2.2.2.2]; have := hm.hba0; omega) (by decide)
    (by rw [hms4.1, hm.hms3.1]; have := hm.hsz0; dsimp only [lidx]; omega) (by dsimp only [lidx]; omega)
    (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) holdL_lt
    (vcExprR_arrow_array h.prog_tags_eq rfl hsb4 fd_dyn_ltree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by
      let lcEl := CTy.const_ (.typedef "uch" (.int .u8))
      have hsz_u8 : sizeofTy prog.tags lcEl = 1 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
      rw [vcExprR_binary_mk, vcExprR_binary_mk]
      refine vcExprR_arr_elem (baseOff := 0) (idx := lc.toNat) (el := lcEl) (elemSz := 1) rfl hsz_u8 (by decide)
        hm4_lc (by omega) (by omega) (vcExprR_var_global_array rfl rfl hlu_lc ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (vcR_var rfl rfl Val.noConfusion ⟨rfl, rfl, rfl, .u32, _, rfl, rfl⟩) hrv_lc_m4 ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := (lcode : Int)) (b := 256) (res := ((lcode + 256 : Nat) : Int))
        (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
        (by simp [valIntNum, show IntKind.u8.signed = false from rfl, hbv_lc_nat])
        rfl (by omega) (by decide) (by omega) ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := ((lcode + 256 : Nat) : Int)) (b := 1) (res := (lidx : Int))
        (Or.inl ⟨rfl, by dsimp only [lidx]; omega⟩) rfl rfl rfl
        (by dsimp only [valIntNum, IntKind.signed]; exact bv32_ti_ofNat (n := lcode + 256) (by omega))
        rfl (by omega) (by decide) (by dsimp only [lidx]; omega) ?_
      exact ⟨rfl, rfl, rfl, .i32, _, rfl, by
        dsimp only [IntKind.signed]; exact bv32_ti_ofNat (n := lidx) (by dsimp only [lidx]; omega)⟩)
    hlt_rd4_pre (fun m5 hbm45 hrdL5 => ?_)
  dsimp only at hbm45 ⊢; rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk5, hsb5, hms5, _⟩ := hbm45.blkRel sblk4 hsb4
  have hlib5 := ((hm.htbm03.trans (TwoBlkMut.of_blkMut1 hm.hne hbm34)).trans
    (TwoBlkMut.of_blkMut1 hm.hne hbm45)).libGlobalsOk hm.hsb0 hm.hk0 hm.hp0 hm.hpk0 hlib
  let dm1 := dist.toNat - 1
  let didx := if dm1 < 256 then dm1 else 256 + dm1 / 128
  let dcode := Zlib.Tables.treesH_vals__dist_code[didx]!.toNat
  have hdcode_lt : dcode < 30 := by
    have := dist_code_nonneg_lt didx (by dsimp only [didx, dm1]; split <;> omega); dsimp only [dcode]; omega
  have holdD_lt : symDtreeFreq pblk0 litBuf nSym dcode + 1 < 65536 := by have := symDtreeFreq_le pblk0 litBuf nSym dcode; omega
  have hdt_rd5_pre : Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat (2504 + 4 * dcode)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk0 litBuf nSym dcode))) := by
    rw [hbm45.readVal_nat_unchanged hsb4 (by omega) (fun j hj => by
          rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits, lidx] at hj ⊢; omega),
        hbm34.readVal_nat_unchanged hm.hsb3 (by omega) (fun j hj => by
          rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hm.hdt_rd3 dcode hdcode_lt
  refine vcD_ctData_inc_u16 (baseOff := 2504) (idx := dcode) (foff := 0) (oldV := symDtreeFreq pblk0 litBuf nSym dcode)
    h.prog_tags_eq rfl hsz_ct hsb5 (hms5.2.2.1.trans (hms4.2.2.1.trans (hm.hms3.2.2.1.trans hm.hrw0)))
    (by rw [hms5.2.2.2.2, hms4.2.2.2.2, hm.hms3.2.2.2.2]; have := hm.hba0; omega) (by decide)
    (by rw [hms5.1, hms4.1, hm.hms3.1]; have := hm.hsz0; omega) (by omega) (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) holdD_lt
    (vcExprR_arrow_array h.prog_tags_eq rfl hsb5 fd_dyn_dtree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcExprR_d_code (dm1 := dm1) h hlib5 rfl rfl (by dsimp only [dm1]; omega) rfl
      (fun _ => ⟨rfl, rfl, rfl, .u8, _, rfl, by
        rw [show IntKind.u8.signed = false from rfl, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
        exact congrArg Nat.cast (bv8_tn_ofNat (Nat.lt_trans hdcode_lt (by decide)))⟩))
    hdt_rd5_pre (fun m6 hbm56 hrdD6 => ?_)
  dsimp only [SymState.exitBlock] at hbm56 ⊢
  simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  rw [hk_norm, vcStmtListGen_singleton_mk]
  let matches1 := (BitVec.ofNat 32 matches0 + 1#32).toNat
  have hma_rd6 : Sem.readVal prog.tags m6 dw.stBid 5928 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 matches1)) := by
    rw [hbm56.readVal_unchanged hsb5 (fun j hj => by
          rw [sizeofTy_int] at hj; rw [show (5928 : Int64).toInt.toNat = 5928 from rfl]; dsimp [IntKind.bytes, IntKind.bits] at hj; omega),
        hbm45.readVal_unchanged hsb4 (fun j hj => by
          rw [sizeofTy_int] at hj; rw [show (5928 : Int64).toInt.toNat = 5928 from rfl]; dsimp [IntKind.bytes, IntKind.bits, lidx] at hj ⊢; omega)]
    rw [show BitVec.ofNat 32 matches1 = BitVec.ofNat 32 matches0 + 1#32 by
      dsimp only [matches1]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]; exact hma_rd4
  have hlt_rd6 : ∀ i < 286, Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk3 litBuf (nSym + 1) i))) := fun i hi => by
    unfold symLtreeFreq; dsimp only
    have hbeq_f : (symDistAt pblk3 litBuf nSym == 0) = false := by rw [hm.hdist_n]; exact beq_false_of_ne (by omega)
    rw [hbeq_f, hm.hlc_n, hm.hfreqL_eq i]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hbm56.readVal_nat_unchanged hsb5 (by omega) (fun j hj => by rw [sizeofTy_int] at hj; dsimp [IntKind.bytes, IntKind.bits] at hj; omega)]
    by_cases hil : lidx = i
    · subst hil; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; rw [Nat.add_zero] at hrdL5; exact hrdL5
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hil), Nat.add_zero]
      rw [hbm45.readVal_nat_unchanged hsb4 (by omega) (fun j hj => by rw [sizeofTy_int] at hj; dsimp [IntKind.bytes, IntKind.bits, lidx] at hj ⊢; omega),
          hbm34.readVal_nat_unchanged hm.hsb3 (by omega) (fun j hj => by rw [sizeofTy_int] at hj; dsimp [IntKind.bytes, IntKind.bits] at hj; omega)]
      exact hm.hlt_rd3 i hi
  have hdt_rd6 : ∀ i < 30, Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk3 litBuf (nSym + 1) i))) := fun i hi => by
    unfold symDtreeFreq; dsimp only; rw [hm.hdist_n, hm.hfreqD_eq i]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : dist.toNat ≠ 0))]
    by_cases hid : dcode = i
    · subst hid; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; rw [Nat.add_zero] at hrdD6; exact hrdD6
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hid), Nat.add_zero]
      rw [hbm56.readVal_nat_unchanged hsb5 (by omega) (fun j hj => by rw [sizeofTy_int] at hj; dsimp [IntKind.bytes, IntKind.bits] at hj; omega),
          hbm45.readVal_nat_unchanged hsb4 (by omega) (fun j hj => by rw [sizeofTy_int] at hj; dsimp [IntKind.bytes, IntKind.bits, lidx] at hj ⊢; omega),
          hbm34.readVal_nat_unchanged hm.hsb3 (by omega) (fun j hj => by rw [sizeofTy_int] at hj; dsimp [IntKind.bytes, IntKind.bits] at hj; omega)]
      exact hm.hdt_rd3 i hi
  exact trTally_finish_tail h hlib hinv hsb_not hlvl0 hsn_m hse_m hroom hdist_le hm
    ((hbm34.trans hbm45).trans hbm56)
    (fun i hi => by
      rcases hi with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)), by omega⟩
      · exact ⟨Or.inl ⟨by dsimp [lidx] at h1; omega, by dsimp [lidx] at h2; omega, by omega⟩, by dsimp [lidx] at h2; omega⟩
      · exact ⟨Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), by omega⟩)
    (BitVec.isLt _) hma_rd6 (fun h0 => False.elim (hd0 h0)) hlt_rd6 hdt_rd6 rfl hk_ret

theorem trTally_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn__tr_tally trTallyAnn (TrTallyPre prog gEnv m0 os0) (FrozenTrTallyPost prog gEnv m0 os0) := by
  rintro m os args _ _ ⟨hlib, sPtr, dist, lc, strmPtr, sb, soff, dw, symNext, symEnd,
     rfl, rfl, rfl, hinv, hsb_not, hlvl0, hsn_m, hse_m, hroom, hlc_lt, hdist_le⟩
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  dsimp only [treesTU_fn__tr_tally, trTallyAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length, List.take, List.zip,
    List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  refine trTally_push3_vc h hinv hsn_m hse_m hroom hlc_lt hdist_le
    (fun m3 litBuf matches0 sblk0 sblk3 pblk0 pblk3 hm => ?_)
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcR_var rfl rfl Val.noConfusion ?_; rw [vcExprR_lit_mk]; unfold vcBinary vcIntBinOp
  dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
  rw [usualArith_u32_i32]; refine ⟨trivial, ?_⟩
  dsimp only [vcBranch, vcTruthy]
  simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte,
    show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 from rfl]
  have hdist_id : (BitVec.ofInt IntKind.u32.bits (dist.toNat : Int)).toNat = dist.toNat := by rw [bitVec_ofInt_toNat]
  rw [hdist_id]
  by_cases hd0 : dist = 0#32
  · have hd0_nat : dist.toNat = 0 := by rw [hd0]; rfl
    rw [hd0_nat, cmpOrd_eq_true rfl, show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    let nSym := symNext / 3
    have holdL_lt : symLtreeFreq pblk0 litBuf nSym lc.toNat + 1 < 65536 := by
      have := symLtreeFreq_le pblk0 litBuf nSym lc.toNat; have := hm.hse_eq; have := hm.hlb_hi; omega
    refine vcD_ctData_inc_u16 (baseOff := 212) (idx := lc.toNat) (foff := 0) (oldV := symLtreeFreq pblk0 litBuf nSym lc.toNat)
      h.prog_tags_eq rfl hsz_ct hm.hsb3 (hm.hms3.2.2.1.trans hm.hrw0)
      (by rw [hm.hms3.2.2.2.2]; have := hm.hba0; omega) (by decide)
      (by rw [hm.hms3.1]; have := hm.hsz0; omega) (by omega) (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) holdL_lt
      (vcExprR_arrow_array h.prog_tags_eq rfl hm.hsb3 fd_dyn_ltree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl rfl (by intro hc; cases hc) ⟨rfl, rfl, rfl, .u32, _, rfl, rfl⟩)
      (hm.hlt_rd3 lc.toNat (by omega)) (fun m4 hbm34 hrdL4 => ?_)
    dsimp only [SymState.exitBlock] at hbm34 ⊢
    simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    rw [vcStmtListGen_singleton_mk]
    have hma_rd4 : Sem.readVal prog.tags m4 dw.stBid 5928 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 matches0)) := by
      rw [hbm34.readVal_unchanged hm.hsb3 (fun j hj => by
        rw [sizeofTy_int] at hj; rw [show (5928 : Int64).toInt.toNat = 5928 from rfl]; dsimp [IntKind.bytes, IntKind.bits] at hj; omega)]
      exact hm.hma_rd3
    have hlt_rd4 : ∀ i < 286, Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk3 litBuf (nSym + 1) i))) := fun i hi => by
      have hd0' : symDistAt pblk3 litBuf nSym = 0 := hm.hdist_n.trans hd0_nat
      have hlc_n' : symLcAt pblk3 litBuf nSym = lc.toNat := hm.hlc_n
      unfold symLtreeFreq; dsimp only; rw [hd0', hlc_n', hm.hfreqL_eq i]
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hilc : lc.toNat = i
      · subst hilc; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; rw [Nat.add_zero] at hrdL4; exact hrdL4
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hilc), Nat.add_zero]
        rw [hbm34.readVal_nat_unchanged hm.hsb3 (by omega) (fun j hj => by rw [sizeofTy_int] at hj; dsimp [IntKind.bytes, IntKind.bits] at hj; omega)]
        exact hm.hlt_rd3 i hi
    have hdt_rd4 : ∀ i < 30, Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk3 litBuf (nSym + 1) i))) := fun i hi => by
      have hd0' : symDistAt pblk3 litBuf nSym = 0 := hm.hdist_n.trans hd0_nat
      unfold symDtreeFreq; dsimp only; rw [hd0', hm.hfreqD_eq i]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by intro h0; exact h0 rfl)), Nat.add_zero]
      rw [hbm34.readVal_nat_unchanged hm.hsb3 (by omega) (fun j hj => by rw [sizeofTy_int] at hj; dsimp [IntKind.bytes, IntKind.bits] at hj; omega)]
      exact hm.hdt_rd3 i hi
    exact trTally_finish_tail h hlib hinv hsb_not hlvl0 hsn_m hse_m hroom hdist_le hm hbm34
      (fun _ ⟨_, _⟩ => ⟨Or.inl ⟨by omega, by omega, by omega⟩, by omega⟩)
      hm.hma0_lt hma_rd4 (fun _ => rfl) hlt_rd4 hdt_rd4 rfl rfl
  · have hd_ne0 : (dist.toNat : Int) ≠ ((0 : Nat) : Int) := fun hz =>
      hd0 (BitVec.eq_of_toNat_eq (Int.ofNat.inj hz))
    rw [cmpOrd_eq_false hd_ne0, show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    exact ⟨fun hc => False.elim (hc rfl), fun _ =>
      trTally_else_vc h hlib hinv hsb_not hlvl0 hsn_m hse_m hroom hlc_lt hdist_le hd0 hm (fun _ => rfl) rfl⟩

private theorem not_mem_bs_of_heap_blk {bs : List BlockId} {m_clean m : Mem} {b : BlockId}
    (hslot : StackSlotExt bs m_clean m) (hh : ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap) : b ∉ bs := by
  intro hm; obtain ⟨blk, hb, hk⟩ := hh; obtain ⟨sblk, hsb, hsk⟩ := hslot.is_stack b hm
  rw [hb, Option.some.injEq] at hsb; subst hsb; rw [hk] at hsk; cases hsk

private theorem trTally_heff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → TrTallyPre prog gEnv m0 os0 m_clean os args →
      FrozenTrTallyPost prog gEnv m0 os0 m os args rv m' os' →
      ∃ mr mb a f, LocalEffect m m' os os' mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  rintro m_clean m m' os os' args rv bs hslot _
    ⟨⟨_, _, _, _, _, _, dw, _, _, _, _, rfl, _, _, hinv_m, _, _, _, _, _, _, hfp, _, _⟩, _, _, heff⟩
  have hst_not := not_mem_bs_of_heap_blk hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.2.1; ⟨b0, hb0, hk0⟩)
  have hpb_not := not_mem_bs_of_heap_blk hslot
    (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList]); ⟨b0, hb0, hk0⟩)
  refine ⟨[], fun b => b = dw.stBid ∨ b = dw.pbufBid, fun _ => False, fun _ => False,
    localEffect_tighten_of_framePreserved heff hfp, fun x hx => ⟨fun ht => touchesBlock_nil x ht, ?_⟩⟩
  rintro (rfl | rfl); exact hst_not hx; exact hpb_not hx

private theorem trTally_hext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      FrozenTrTallyPost prog gEnv m0 os0 m0' os0' args rv m1 os' →
      FrozenTrTallyPost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  rintro m0' m1 m2 os0' os' args rv hnb hblks
    ⟨⟨hos, hlib', sPtr, dist, lc, strmPtr, dw, symNext, symEnd, r,
      harg, hsp, hret, hr01, hinv0, hinv1, hsn0, hse0, hsn1, hroom6, hun, hfp, hspost, hnhl⟩, dw2, hhd2, heff⟩
  rcases hsp with rfl
  obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
    cases strmPtr with | ptr sb soff => exact ⟨sb, soff, rfl⟩ | _ => have := hinv1.1.2.2.1; simp [readField?] at this
  exact ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib', .ptr dw.stBid 0, dist, lc, .ptr sb soff, dw,
      symNext, symEnd, r, harg, rfl, hret, hr01, hinv0, deflateStateInv_congr_all hblks hinv1,
      hsn0, hse0, (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hsn1, hroom6,
      fun fld hnf => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hun fld hnf),
      FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hnb hblks hspost,
      NoHeapLeak.congr_blocks_right hblks hnhl⟩, dw2, hhd2, localEffect_of_mem_ext heff hnb hblks⟩

private theorem trTally_hpre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → TrTallyPre prog gEnv m0 os0 m_clean os args → TrTallyPre prog gEnv m0 os0 m os args := by
  rintro m_clean m os args bs hslot ⟨hlib, _, dist, lc, _, sb, soff, dw, symNext, symEnd,
     rfl, rfl, rfl, hinv, hsb, hlvl0, hsn, hse, hroom, hlc, hdist⟩
  obtain ⟨sblk, hsb_c, _⟩ := hinv.1.2.1
  have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hsb_c)
  exact ⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, dist, lc, .ptr sb soff, sb, soff, dw,
    symNext, symEnd, rfl, rfl, rfl, stackSlotExt_deflateStateInv h hslot hinv, hsb,
    fun lvl hl => hlvl0 lvl ((readIntField?_congr_block prog.tags hst_eq.symm).trans hl),
    (readNatField?_congr_block prog.tags hst_eq).trans hsn,
    (readNatField?_congr_block prog.tags hst_eq).trans hse, hroom, hlc, hdist⟩

private theorem trTally_hdrop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
      TrTallyPre prog gEnv m0 os0 m_clean os args → FrozenTrTallyPost prog gEnv m0 os0 m os args rv m_after os' →
      FrozenTrTallyPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rintro m_clean m m_after os os' args rv bs hslot hstk
    ⟨hlib_c, _, _, _, _, sb_c, soff_c, dw_c, _, _, harg_c, rfl, rfl, hinv_c, _⟩
    ⟨⟨hos, hlib_a, _, dist, lc, strmPtr, dw, symNext, symEnd, r,
      harg, hsp, hret, hr01, hinv_m, hinv_a, hsn_m, hse_m, hsn_a, hroom6, hun, hfp, hspost, hnhl⟩, _, _, heff⟩
  rcases hsp with rfl
  have hst_not := not_mem_bs_of_heap_blk hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.2.1; ⟨b0, hb0, hk0⟩)
  have hst_c := hslot.agree dw.stBid hst_not; have hst_d := dropBlks_blocks_not_mem m_after bs hst_not
  obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
    cases strmPtr with | ptr sb soff => exact ⟨sb, soff, rfl⟩ | _ => have := hinv_m.1.2.2.1; simp [readField?] at this
  have hsb_not : sb ∉ bs := by
    have hst_eq_c : dw.stBid = dw_c.stBid := by rw [harg_c] at harg; injection harg with hp; exact ((Val.ptr.inj hp).1).symm
    obtain ⟨sblk_c, hsb_c_some, _⟩ := hinv_c.1.2.1
    have hstrm_eq : (.ptr sb soff : Val) = .ptr sb_c soff_c := by
      have h1 := hinv_m.1.2.2.2.2.2.2.2.1
      rw [hst_eq_c, readField?_congr_block prog.tags (hslot.agree dw_c.stBid (hslot.not_mem_of_some hsb_c_some))] at h1
      exact Option.some.inj (h1.symm.trans hinv_c.1.2.2.2.2.2.2.2.1)
    injection hstrm_eq with hsb_eq _; subst hsb_eq
    obtain ⟨str_blk, hstr_blk⟩ := Option.isSome_iff_exists.mp (DeflateStateInvCore.strm_blk_some h hinv_c.1)
    exact hslot.not_mem_of_some hstr_blk
  exact ⟨⟨hos, hos ▸ hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a),
      .ptr dw.stBid 0, dist, lc, .ptr sb soff, dw, symNext, symEnd, r, harg, rfl, hret, hr01,
      stackSlotExt_deflateStateInv_back hslot hsb_not hinv_m, stackSlotExt_drop_deflateStateInv hslot hstk hsb_not hinv_a,
      (readNatField?_congr_block prog.tags hst_c.symm).trans hsn_m,
      (readNatField?_congr_block prog.tags hst_c.symm).trans hse_m,
      (readNatField?_congr_block prog.tags hst_d).trans hsn_a, hroom6,
      fun fld hnf => (readField?_congr_block prog.tags hst_d).trans ((hun fld hnf).trans (readField?_congr_block prog.tags hst_c)),
      FramePreserved.dropBlks_step hslot hfp, StackPostPreserved.dropBlks_step hslot hspost, hslot.drop_noHeapLeak hnhl⟩,
    dw, by rw [harg]; rfl, (localEffect_tighten_of_framePreserved heff hfp).post_drop hslot (fun _ _ h => h)⟩

noncomputable def trTallySpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn__tr_tally
      (TrTallyPre prog gEnv m0 os0) (FrozenTrTallyPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn__tr_tally trTallyAnn (TrTallyPre prog gEnv m0 os0) (FrozenTrTallyPost prog gEnv m0 os0)
    h.prog_fns__tr_tally trTallyAnn_erase
    (fun p hp => by simp [treesTU_fn__tr_tally] at hp; rcases hp with rfl | rfl | rfl <;> rfl) (Or.inl rfl)
    trTally_heff trTally_hext (trTally_hpre h) (trTally_hdrop h) (trTally_vcFn h userExt)

end Zlib.Proof.TreesTallyDetect
