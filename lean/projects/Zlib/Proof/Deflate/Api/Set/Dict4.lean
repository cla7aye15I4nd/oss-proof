import Zlib.Proof.Deflate.Api.Set.Dict3
import Zlib.Proof.Deflate.Api.Copy.Copy10
import Zlib.Proof.Gzlib.Core

/-!
# `deflateSetDictionary` body: `wrap = s->wrap;` and the guard (`Zlib.Proof.DeflateApiSetDict4`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Loop annotations of the `deflateSetDictionary` rest: loop 0 is `CLEAR_HASH`'s `do { … } while (0)`. -/
def sdCfg (L1 L2 : LoopAnn) : AnnConfig where
  loops := fun i => match i with
    | 0 => some ⟨fun s0 n s1 => s1 = s0 ∧ n = 0, fun _ => 0⟩
    | 1 => some L1
    | 2 => some L2
    | _ => none

/-- Loop 1 is `while (s->lookahead >= MIN_MATCH)`, loop 2 its inner `do … while (--n)`; their
annotations are parameters, fixed only by the segment that contains them. -/
def sdRestAnn (L1 L2 : LoopAnn) : List AnnStmt := (annotateCStmtListAux (sdCfg L1 L2) 0 0 sdRestC).1

/-- Placeholder loop annotation for definitions that only look at the statements before the loop. -/
def sdLA0 : LoopAnn := ⟨fun _ _ _ => False, fun _ => 0⟩

variable {L1 L2 : LoopAnn}

def sdRegsW (stBid : BlockId) (dictPtr : Val) (dlen : BitVec IntKind.u32.bits) (strmPtr : Val)
    (w : BitVec IntKind.i32.bits) : RegEnv :=
  [("next", .undef, (CTy.int IntKind.u8).const_.ptr),
   ("avail", .undef, .int .u32), ("wrap", .int .i32 w, .int .i32),
   ("n", .undef, .typedef "uInt" (.int .u32)),
   ("str", .undef, .typedef "uInt" (.int .u32)),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("dictLength", .int .u32 dlen, .typedef "uInt" (.int .u32)),
   ("dictionary", dictPtr, (CTy.typedef "Bytef" (.typedef "Byte" (.int .u8))).const_.ptr),
   ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

def sdStateW (stBid : BlockId) (dictPtr : Val) (dlen : BitVec IntKind.u32.bits) (strmPtr : Val)
    (w : BitVec IntKind.i32.bits) (m : Mem) (os : OSState) : SymState :=
  { regs := sdRegsW stBid dictPtr dlen strmPtr w, stack := [], mem := m, os := os }

/-- The negation of the `deflateSetDictionary` guard
`wrap == 2 || (wrap == 1 && status != INIT_STATE) || lookahead || (wrap == 0 && strstart != block_start)`. -/
def SDGuardOK (tags : TypeEnv) (m : Mem) (stBid : BlockId) (w : Int) : Prop :=
  w ≠ 2 ∧ (w = 1 → readIntField? tags m (.ptr stBid 0) "internal_state" "status" = some 42) ∧
  readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some 0 ∧
  (w = 0 → ∃ ss : Nat, readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    readIntField? tags m (.ptr stBid 0) "internal_state" "block_start" = some ss)

/-- `deflateSetDictionary` after `wrap = s->wrap;` and the guard. -/
def SDRest1Seg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (L1 L2 : LoopAnn) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → SDEnt prog.tags mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    (∃ v, readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some v) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some n) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "total_in" = some n) →
    Readable mc (.ptr dictB dictOff) dlen.toNat →
    DisjointFrom (.ptr dictB dictOff) (fun b => b ∈ dw.ownedList ∨ b = sb) →
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w →
    SDGuardOK prog.tags mc dw.stBid w →
    (∀ (r : BitVec IntKind.i32.bits) (m' : Mem), LibGlobalsOk prog gEnv m0 os0 m' os →
      SetDictMutPost prog gEnv mc os (.ptr sb soff) m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := sdRegsW dw.stBid (.ptr dictB dictOff) dlen (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w),
        stack := [], mem := mc, os := os } ((sdRestAnn L1 L2).drop 2)

set_option hygiene false in
local macro "sd_go" : tactic => `(tactic| iterate 40 (all_goals (try (first
  | exact hret _ _ hlib (Or.inl (MemBlocksUnchanged.refl _))
  | exact ⟨by decide, hret _ _ hlib (Or.inl (MemBlocksUnchanged.refl _))⟩
  | exact absurd hla_bv hc
  | (refine ⟨rfl, by decide, fun e => absurd e (by decide), hla, fun _ => ⟨strstart, hss, ?_⟩⟩
     rw [hbs]; congr 1
     have e1 : (BitVec.ofInt IntKind.i64.bits ↑(BitVec.ofNat IntKind.u32.bits strstart).toNat).toInt = strstart := by
       rw [show (BitVec.ofNat IntKind.u32.bits strstart).toNat = strstart by simp [IntKind.bits]; omega]
       exact i64_toInt_ofInt (by simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
         IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega)
     have e2 : (BitVec.ofInt IntKind.i64.bits blockStart).toInt = blockStart :=
       i64_toInt_ofInt (by simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
         IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega)
     rw [e1, e2] at hc
     refine Classical.byContradiction fun hne => ?_
     have hne' : (strstart : Int) ≠ blockStart := fun e => hne e.symm
     simp [bne_iff_ne, hne'] at hc)
  | (refine ⟨rfl, by decide, fun _ => ?_, hla, fun e => absurd e (by decide)⟩
     simp only [List.mem_cons, List.mem_nil_iff, or_false] at hstmem
     rcases hstmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       first | exact hst | exact absurd hc (by decide))
  | exact ⟨rfl, by decide, fun e => absurd e (by decide), hla, fun e => absurd e (by decide)⟩
  | exact ⟨rfl, by decide, fun _ => hst, hla, fun e => absurd e (by decide)⟩
  | exact ⟨rfl, by decide, fun e => absurd e (by decide), hla, fun _ => ⟨strstart, hss, hbs⟩⟩
  | exact absurd hc (by decide)
  | exact absurd hc hla_bv
  | refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hst_rf ?_
  | refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hla_rf ?_
  | refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hss_rf ?_
  | refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hbs_rf ?_
  | (refine ⟨fun hc => absurd rfl hc, fun _ => ?_⟩)
  | (refine ⟨fun _ => ?_, fun hc => absurd (by decide) hc⟩)
  | (refine ⟨fun hc => ?_, fun hc => ?_⟩)
  | dapi_steps))))

set_option maxHeartbeats 20000000 in
theorem sdRestSeg_of_rest1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hr1 : SDRest1Seg h userExt L1 L2) :
    SDRestSeg h userExt (sdRestAnn L1 L2) := by
  intro K mc os sb soff dw dictB dictOff dlen hlib htc hdw hent hsb_not hni hai hti hrd hdisj hret
  rw [show (sdRestAnn L1 L2) = (sdRestAnn L1 L2).headD (.block []) :: ((sdRestAnn L1 L2).drop 1).headD (.block []) ::
    ((sdRestAnn L1 L2).drop 2) from rfl]
  generalize hR : (sdRestAnn L1 L2).drop 2 = R
  dsimp only [sdRestAnn, sdRestC, sdBodyList, deflateTU_fn_deflateSetDictionary, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD, sdRegs]
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, _, hst_rd, _, _, _, _, _, ⟨st, hst, hstmem⟩, ⟨w, hw, hwlo, hwhi⟩, _, _, ⟨wbits, wsz, wmask, winSize, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart,
    lookahead, prevLen, maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk, hbs, _, _, _, hss, _,
    hla, _⟩⟩, _⟩ := hdw.1
  have hw_rf := readField?_i32_of_readIntField? (fd := dcFd "wrap") hok_d rfl rfl rfl hw
  have hst_rf := readField?_i32_of_readIntField? (fd := dcFd "status") hok_d rfl rfl rfl hst
  have hla_rf := readField?_u32_of_readNatField? (fd := dcFd "lookahead") hok_d rfl rfl rfl hla
  have hss_rf := readField?_u32_of_readNatField? (fd := dcFd "strstart") hok_d rfl rfl rfl hss
  obtain ⟨hbs_lo, hbs_hi, hbs_rv⟩ :=
    Zlib.Proof.GzlibCore.readVal_i64_of_readIntField?_schema (fd := dcFd "block_start") hok_d rfl rfl rfl hbs
  have hbs_rf : readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "block_start" =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits blockStart)) := by
    cases hrf : readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "block_start" with
    | none => unfold readIntField? at hbs; rw [hrf] at hbs; cases hbs
    | some v => rw [readVal_of_readField?_schema (fd := dcFd "block_start") hok_d rfl rfl hrf] at hbs_rv; rw [hbs_rv]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) hw_rf ?_
  dapi_steps
  refine ⟨⟨_, rfl⟩, ?_⟩
  refine vcStmtListGen_if_join (fun s' =>
      s' = sdStateW dw.stBid (.ptr dictB dictOff) dlen (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w) mc os ∧
      SDGuardOK prog.tags mc dw.stBid w) ?_ ?_
  rotate_left
  · rintro s' ⟨rfl, hg⟩
    subst hR
    exact hr1 K mc os sb soff dw dictB dictOff dlen w hlib htc hdw hent hsb_not hni hai hti hrd hdisj hw hg hret
  have hla32 : lookahead < 2 ^ 32 :=
    (readVal_u32_of_readNatField?_schema (fd := dcFd "lookahead") hok_d rfl rfl rfl hla).1
  have hss32 : strstart < 2 ^ 32 :=
    (readVal_u32_of_readNatField?_schema (fd := dcFd "strstart") hok_d rfl rfl rfl hss).1
  obtain rfl | rfl | rfl | rfl | rfl : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by omega
  all_goals by_cases hla0 : lookahead = 0
  all_goals first
    | (subst hla0; have hla_bv : True := trivial; sd_go)
    | (have hla_bv : BitVec.ofNat IntKind.u32.bits lookahead ≠ 0 := by
        intro e; have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this
        have h0 : (0 : BitVec IntKind.u32.bits).toNat = 0 := rfl
        rw [h0] at this; simp only [IntKind.bits] at this; omega
       sd_go)


theorem deflateSetDictionary_safe_of_rest1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hr1 : SDRest1Seg h userExt L1 L2) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract := by
  refine deflateSetDictionary_safe_of_rest h ?_
  obtain ⟨annA, annTl, e⟩ : ∃ annA annTl, (sdRestAnn L1 L2) = annA :: annTl := ⟨_, _, rfl⟩
  exact ⟨annA, annTl, by rw [← e]; rfl, e ▸ sdRestSeg_of_rest1 h userExt hr1⟩

end Zlib.Proof.DeflateApi
