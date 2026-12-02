import Zlib.Proof.Deflate.Main.Gz.StepA
import Zlib.Proof.Deflate.Api.Bound5

/-!
# `deflate()` HCRC_STATE — `if (s->gzhead->hcrc) { … }` (`Zlib.Proof.DeflateMainGzHcrcIf`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def dmgHCond : CExpr := match dmgIfI 4 with | .ifStmt c _ _ => c | _ => .lit 0
def dmgHThen : AnnStmt := match dmgIfI 4 with | .ifStmt _ t _ => t | x => x

theorem dmg_hif_eq : dmgIfI 4 = .ifStmt dmgHCond dmgHThen none := rfl

/-- The continuation of the HCRC `if`. -/
abbrev dmgHK (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (dw : DeflateWitness) (lf : Int) : ContPost :=
  { dmBlkK { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
      normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush st dw lf (4 + 1) } with
    normal := fun s' => ∃ mm', DMGzIfOut prog gEnv m0 os0 m3 mm' os sb soff flush dw lf 4 ∧
      s' = dmS sb soff flush st lf mm' os }

/-- Named hypothesis: the `hcrc != 0` branch of HCRC_STATE. -/
def DMGzHThen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 103 →
    ∀ hb hoff, readField? prog.tags mm (.ptr st 0) "internal_state" "gzhead" = some (.ptr hb hoff) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmgHK prog gEnv m0 os0 m3 os sb soff flush st dw lf) (dmS sb soff flush st lf mm os) dmgHThen

theorem dmGzIfVC4_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DMGzHThen h userExt B) : DMGzIfVC h userExt B 4 := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hn hs
  have ht' := ht m mc m3 os sb soff flush st lf dw hc mm hi hs
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  have hinvm := hi.1.2.2.1
  -- the header
  obtain ⟨owned, hd, nextOut, availOut, hown, hgz, _, _, hphase⟩ := hi.2.2.2.1 (fun sv hsv => by
    rw [hs] at hsv; injection hsv with e; subst e; decide)
  obtain ⟨hready, hdcase⟩ := hphase _ hs (by decide) (by decide)
  obtain ⟨gz, hgz', hgzs⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.1
  rw [hgz] at hgz'; injection hgz' with e; subst e
  rcases hgzs with rfl | ⟨hb, hoff, rfl⟩
  · exact absurd (hinvm.2.1.2.1 hgz 103 hs) (by decide)
  rcases hready with h0 | ⟨htcH, _, _, _, _, ⟨vcrc, hcrc⟩, _⟩
  · cases h0
  have hok_h := gzHeaderLayoutOK_of_init h
  have hfl_crc : fieldLayout? prog.tags (.structTy "gz_header_s") "hcrc" = some (68, .int .i32) :=
    hok_h.fieldLayoutSome ⟨"hcrc", 68, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "hcrc") (by rfl)).1
  have hrv_crc : Sem.readVal prog.tags mm hb (Int64.ofInt (hoff.toInt + ((68 : Nat) : Int))) (.int .i32) =
      some vcrc := by
    have := hcrc; unfold readField? at this; rw [hfl_crc] at this; simpa [bind, Option.bind] using this
  obtain ⟨cbv, rfl⟩ := Zlib.Proof.DeflateApi.readVal_int_shape hrv_crc
  have hok_d := internalStateLayoutOK_of_init h
  have hsA := (dmg_structAt h hinvm).withField (fld := "gzhead") (by deflate_schema_field_tac)
    (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgz)
  have hblk : ∃ blk, mm.blocks hb = some blk := by
    rcases htcH with ⟨b, o, blk, hp, hb', _⟩; cases hp; exact ⟨blk, hb'⟩
  rw [dmg_hif_eq]
  dsimp only [dmS, dmRegs3]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  dsimp only [dmgHCond, dmgIfI, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  refine Zlib.Proof.DeflateApi.vcExprR_s_gzhead_fld hsA (by reg_lookup_tac) (FieldVals.set_self _ _ _) hblk hfl_crc
    (Or.inl ⟨_, rfl⟩) hrv_crc ?_
  simp only [vcBranch, vcTruthy]
  refine ⟨fun hc' => ht' hb hoff hgz, fun hc' => ?_⟩
  first
    | exact ⟨mm, ⟨hi.1, hs, fun h4 => absurd h4 (by decide), hi.2.2.2.2.1, hi.2.2.2.2.2.1 _ hs (by decide), hi.2.2.2.2.2.2.1⟩, rfl⟩
    | (simp only [SymState.exitBlock]; exact ⟨mm, ⟨hi.1, hs, fun h4 => absurd h4 (by decide), hi.2.2.2.2.1, hi.2.2.2.2.2.1 _ hs (by decide), hi.2.2.2.2.2.2.1⟩, rfl⟩)

def dmgHT : List AnnStmt := match dmgHThen with | .block l => l | _ => []
def dmgHRoom : AnnStmt := dmgHT.headD (.block [])
def dmgHRoomCond : CExpr := match dmgHRoom with | .ifStmt c _ _ => c | _ => .lit 0
def dmgHRoomThen : AnnStmt := match dmgHRoom with | .ifStmt _ t _ => t | x => x

theorem dmg_hthen_eq : dmgHThen = .block (dmgHRoom :: dmgHT.drop 1) := rfl
theorem dmg_hroom_eq : dmgHRoom = .ifStmt dmgHRoomCond dmgHRoomThen none := rfl
theorem dmg_hroomthen_eq : dmgHRoomThen = .block [dmgFpCall, dmgIfPend] := rfl

theorem dmg_u64_add2 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : Nat}
    {K : Val → CTy → Prop} (hK : K (.int .u64 (BitVec.ofNat 64 (a + 2))) (.int .u64)) :
    vcBinary cfg tags m .add (.int .u64 (BitVec.ofNat 64 a)) (.int .u64)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 2)) (.int .i32) K := by
  dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.usualArith .u64 .i32 = .u64 from rfl]
  dsimp only [IntKind.signed, valIntNum]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun hf => False.elim hf, ?_⟩
  have hadd_eq : BitVec.ofInt IntKind.u64.bits (BitVec.ofNat IntKind.u64.bits a).toNat +
      BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 2).toInt = BitVec.ofNat IntKind.u64.bits (a + 2) := by
    have h1 : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 2).toInt).toNat = 2 := by decide
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h1]
    simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    omega
  first | (rw [hadd_eq]; exact hK) | (simp only [IntKind.bits] at hadd_eq ⊢; rw [hadd_eq]; exact hK)

theorem dmg_u64_gt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    {t2 : CTy} (ht2 : t2.intKind? = some .u64)
    {K : Val → CTy → Prop} (hK : K (.int .i32 (if b < a then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.int .u64 (BitVec.ofNat 64 a)) (.int .u64) (.int .u64 (BitVec.ofNat 64 b)) t2 K := by
  unfold vcBinary vcIntBinOp
  rw [ht2]
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .u64 .u64 = .u64 := rfl
  by_cases hab : b < a
  · simp only [hab, ↓reduceIte] at hK
    simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, IntKind.bits, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hab]
      using hK
  · simp only [hab, ↓reduceIte] at hK
    simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, IntKind.bits, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hab]
      using hK

theorem dmg_room {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {mm : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int} {p q : Nat}
    (hp : readNatField? prog.tags mm (.ptr st 0) "internal_state" "pending" = some p)
    (hq : readNatField? prog.tags mm (.ptr st 0) "internal_state" "pending_buf_size" = some q)
    (hpq : p + 2 < 2 ^ 64)
    (hthen : q < p + 2 → vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv
      (.int .i32) K (dmS sb soff flush st lf mm os) dmgHRoomThen)
    (hskip : p + 2 ≤ q → K.normal (dmS sb soff flush st lf mm os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush st lf mm os) dmgHRoom := by
  have hok_d := internalStateLayoutOK_of_init h
  rw [dmg_hroom_eq]
  dsimp only [dmS, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  dsimp only [dmgHRoomCond, dmgHRoom, dmgHT, dmgHThen, dmgIfI, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn,
    deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append,
    List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_steps
  obtain ⟨hp64, _⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) rfl hp
  obtain ⟨hq64, _⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) rfl hq
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending") (b := st)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hp
  rw [vcExprR_lit_mk]
  vc_steps
  refine dmg_u64_add2 ?_
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending_buf_size") (b := st)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hq
  refine dmg_u64_gt (by omega) hq64 rfl ?_
  simp only [vcBranch, vcTruthy]
  refine ⟨fun hc => hthen (Classical.byContradiction fun e => hc (by simp [e])), fun hc => ?_⟩
  have hle : p + 2 ≤ q := Classical.byContradiction fun e => hc (by simp [show q < p + 2 by omega, IntKind.bits])
  first
    | exact hskip hle
    | (vc_steps; exact hskip hle)

end Zlib.Proof.DeflateMainGz
