import Zlib.Proof.Deflate.Main.Gz.Blk2

/-!
# `deflate()` EXTRA / NAME / COMMENT — the leading `if (s->gzhead->fld != Z_NULL)` (`Zlib.Proof.DeflateMainGzIfN`)

`dmGzIfVCG_of`: `DMGzIfVCG i` from the then-branch obligation `DMGzIfThen i` and, for EXTRA and NAME, the
named hypothesis `DMGzIdx0 i` (finding Z9: with the field `NULL` the code does not touch `gzindex`, so
`gzindex = 0` must come from the state invariant, which does not record it).

Hand-off (top of the gzip-state development):
* `dmGzStatesC_of5` / `dmGzStates_of5` (shared `DMGzStates`) are the best theorems. Open hypotheses:
  `DMGzSymZero` (Z7, shared version only), `DMGzIdx0 1`, `DMGzIdx0 2` (Z9), `DMGzIfThen 1/2/3`.
* `DMGzIfThen 1/2/3` are unprovable against the frozen `deflateMainAnn = annotateCStmt {} _` (Z10,
  `dmg_z10_doWhile` / `dmg_z10_while`): every loop carries the invariant `False`. They become provable once
  the annotation supplies loop invariants; the statements do not depend on the annotation's content.
* Fully proved: GZIP_STATE (both `gzhead` branches: `DeflateMainGzNull*`, `DeflateMainGzElse*`), HCRC_STATE,
  the status steps of EXTRA/NAME/COMMENT (`dmGzStStepG_of`, `DeflateMainGzBlk2`), the `NULL` arms of the three
  leading `if`s (this file).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def dmgFld : Nat → String
  | 1 => "extra" | 2 => "name" | _ => "comment"

def dmgFOff : Nat → Nat
  | 1 => 24 | 2 => 40 | _ => 56

def dmgIfT (i : Nat) : AnnStmt := match dmgIfI i with | .ifStmt _ t _ => t | x => x

theorem dmg_ifI_eq : ∀ i, 1 ≤ i → i ≤ 3 → dmgIfI i =
    .ifStmt (.binary .ne (.arrow (.arrow (.var "s") "gzhead") (dmgFld i)) (.lit 0)) (dmgIfT i) none
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl

/-- Named hypothesis (Z9): with the header field of block `i` `NULL`, `gzindex = 0`. -/
def DMGzIdx0 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (i : Nat) : Prop :=
  ∀ (m3 mm : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) (lf : Int) (hb : BlockId) (ho : Int64),
    DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) →
    readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) →
    readField? prog.tags mm (.ptr hb ho) "gz_header_s" (dmgFld i) = some .null →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzindex" = some 0

/-- Named hypothesis: the then-branch of the leading `if` of block `i` (the copy loop). -/
def DMGzIfThen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some (dmgK i) →
    ∀ hb ho fb fo, readField? prog.tags mm (.ptr st 0) "internal_state" "gzhead" = some (.ptr hb ho) →
    readField? prog.tags mm (.ptr hb ho) "gz_header_s" (dmgFld i) = some (.ptr fb fo) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { dmBlkK { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush st dw lf (i + 1) } with
        normal := fun s' => ∃ mm', DMGzIfOutG prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
          s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) (dmgIfT i)

theorem dmGzIfVCG_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hz : i < 3 → DMGzIdx0 prog gEnv m0 os0 i) (ht : DMGzIfThen h userExt B i) :
    DMGzIfVCG h userExt B i := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hn hs
  have ht' := ht m mc m3 os sb soff flush st lf dw hc mm hi hn hs
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  rw [dmg_ifI_eq i hi1 hi3]
  dsimp only [dmS, dmRegs3]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  vc_steps
  have hok_d := internalStateLayoutOK_of_init h
  have hok_h := gzHeaderLayoutOK_of_init h
  have hinvm := hi.1.2.2.1
  have hkL : dmgK i ∈ ([69, 73, 91, 103] : List Int) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have hkL' : dmgK i ∈ ([57, 69, 73, 91, 103] : List Int) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have hhdr := hi.2.2.2.1 (fun sv hsv => by rw [hs] at hsv; injection hsv with e; subst e; exact hkL')
  have hnb : dmgK i ≠ 113 := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have hnf : dmgK i ≠ 666 := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have hhstrong := dmg_hdrNB_of hhdr hs hnb hnf
  obtain ⟨owned, hd, _, _, hown, hgzm, hready, _, _, _⟩ := id hhstrong
  obtain ⟨hb, ho, rfl⟩ : ∃ hb ho, hd = .ptr hb ho := by
    rcases hready with h0 | ⟨htc, _⟩
    · subst h0; exact absurd (hinvm.2.1.2.1 hgzm _ hs) (fun hn => hn hkL)
    · rcases htc with ⟨b, o, _, hp, _⟩; exact ⟨b, o, hp⟩
  have hdj : DisjointFrom (.ptr hb ho) owned := by
    rcases hready with h0 | ⟨_, hdj, _⟩
    · cases h0
    · exact hdj
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hbS : hb ≠ dw.stBid := fun e => hdj hb rfl (hown _ (e ▸ hstO))
  have H := dmg_hf_of_ready hok_h hready
  have hsa := dmg_structAt h hinvm
  have hsaG := hsa.withField (fld := "gzhead") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgzm)
  have M0 : ∀ p ∈ ([] : List (BlockId × Int64 × Nat)), p = (dw.stBid, Int64.ofInt 40, 8) := fun _ hp => by cases hp
  have hbk : ∃ blk, mm.blocks hb = some blk := by
    have := H.blk
    cases e : mm.blocks hb with
    | none => rw [e] at this; cases this
    | some blk => exact ⟨blk, rfl⟩
  have F : fieldLayout? prog.tags (.structTy "gz_header_s") (dmgFld i) =
      some (dmgFOff i, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · exact hok_h.fieldLayoutSome ⟨"extra", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
        (StructSchema.field?_mem (fld := "extra") (by rfl)).1
    · exact hok_h.fieldLayoutSome ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
        (StructSchema.field?_mem (fld := "name") (by rfl)).1
    · exact hok_h.fieldLayoutSome ⟨"comment", 56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
        (StructSchema.field?_mem (fld := "comment") (by rfl)).1
  obtain ⟨fp, hfp, hfps⟩ : ∃ fp, readField? prog.tags mm (.ptr hb ho) "gz_header_s" (dmgFld i) = some fp ∧
      (fp = .null ∨ ∃ b o, fp = .ptr b o) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · exact H.extra
    · exact H.name
    · exact H.comment
  refine dmg_hfld M0 hsaG (by reg_lookup_tac) (by vc_field_vals_tac) hbS hbk F (Or.inr ⟨_, rfl⟩) hfp ?_
  vc_steps
  rcases hfps with rfl | ⟨fb, fo, rfl⟩
  · refine dmg_pne_null rfl (by decide) ?_
    simp only [vcBranch, vcTruthy]
    refine ⟨fun h0 => absurd h0 (by decide), fun _ => ⟨mm, ⟨⟨hi.1, hs, hhstrong, hi.2.2.2.2.1,
      (hi.2.2.2.2.2.1 _ hs (by rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide)), hi.2.2.2.2.2.2.1⟩, fun hi3' => hz hi3' _ _ _ _ _ _ _ _ _ _ hi hs hgzm hfp⟩, rfl⟩⟩
  refine dmg_pne_ptr rfl (by decide) ?_
  simp only [vcBranch, vcTruthy]
  exact ⟨fun _ => ht' hb ho fb fo hgzm hfp, fun h0 => absurd (by decide) h0⟩

/-- Finding Z10 (formal witness): `deflateMainAnn = annotateCStmt {} _` gives every loop the invariant
`fun _ _ _ => False`, and the strict VC of such a loop is `False` (its first conjunct is the invariant at entry).
The then-branches of EXTRA (`while`), NAME and COMMENT (`do … while (val != 0)`, plus the `HCRC_UPDATE`
`do … while (0)`) all reach such loops, so `DMGzIfThen 1/2/3` are unprovable against the frozen annotation. -/
theorem dmg_z10_doWhile {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {body : AnnStmt} {c : CExpr} {meas : SymState → Nat} :
    ¬ vcStmtGen true prog cfg contracts baseEnv retTy k s (.doWhileLoop body c (fun _ _ _ => False) meas) := by
  intro hv
  rw [vcStmtGen_doWhileLoop_mk] at hv
  exact hv.1

theorem dmg_z10_while {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {body : AnnStmt} {c : CExpr} {meas : SymState → Nat} :
    ¬ vcStmtGen true prog cfg contracts baseEnv retTy k s (.whileLoop c body (fun _ _ _ => False) meas) := by
  intro hv
  rw [vcStmtGen_whileLoop_mk] at hv
  exact hv.1

theorem dmGzStatesC_of5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hz1 : DMGzIdx0 prog gEnv m0 os0 1) (hz2 : DMGzIdx0 prog gEnv m0 os0 2)
    (t1 : DMGzIfThen h userExt B 1) (t2 : DMGzIfThen h userExt B 2) (t3 : DMGzIfThen h userExt B 3) :
    DMGzStatesC h userExt B :=
  dmGzStatesC_of4 h userExt B
    (dmGzIfVCG_of h userExt B 1 (by decide) (by decide) (fun _ => hz1) t1)
    (dmGzIfVCG_of h userExt B 2 (by decide) (by decide) (fun _ => hz2) t2)
    (dmGzIfVCG_of h userExt B 3 (by decide) (by decide) (fun h3 => absurd h3 (by decide)) t3)

theorem dmGzStates_of5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hz : DMGzSymZero prog gEnv m0 os0)
    (hz1 : DMGzIdx0 prog gEnv m0 os0 1) (hz2 : DMGzIdx0 prog gEnv m0 os0 2)
    (t1 : DMGzIfThen h userExt B 1) (t2 : DMGzIfThen h userExt B 2) (t3 : DMGzIfThen h userExt B 3) :
    DMGzStates h userExt B :=
  dmGzStates_of_C h userExt B (dmGzStatesC_of5 h userExt B hz1 hz2 t1 t2 t3) hz

end Zlib.Proof.DeflateMainGz
