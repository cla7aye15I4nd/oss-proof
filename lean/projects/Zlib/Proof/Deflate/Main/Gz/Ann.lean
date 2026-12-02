import Zlib.Proof.Deflate.Main.Gz.IfN

/-!
# `deflate()` gzip header states — existential loop annotation (`Zlib.Proof.DeflateMainGzAnn`)

`DMGzStatesE` is the shared `DMGzStates` with the frozen statement list `dmGzStmts` replaced by
`∃ ann, AnnStmt.eraseList ann = AnnStmt.eraseList dmGzStmts ∧ vcStmtListGen … ann` (everything else identical;
`dmGzStatesE_of_shared` is the implication from the shared form). The chosen annotation `dmgAnn` keeps blocks 0
and 4 and re-annotates the `if (s->gzhead->fld != Z_NULL)` then-branch of blocks 1–3 with
`annotateCStmt (dmgCfg L)`: loop 0 (the copy loop) gets `L`, every other loop (`HCRC_UPDATE`'s
`do … while (0)`) the trivial `dmgTrivLoop` (`s = s0`, measure 0).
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

def dmgTrivLoop : LoopAnn := ⟨fun s0 _ s => s = s0, fun _ => 0⟩

def dmgCfg (L : LoopAnn) : AnnConfig := { loops := fun k => if k = 0 then some L else some dmgTrivLoop }

/-- The C statement list of the five gzip-state blocks. -/
def dmgCStmts : List CStmt := match deflateTU_fn_deflate.body with | .block l => (l.drop 12).take 5 | _ => []
def dmgIfTC (i : Nat) : CStmt :=
  match (dmgCStmts.drop i).headD .nop with
  | .ifStmt _ (.block (.ifStmt _ t none :: _)) none => t
  | x => x

theorem dmg_ifT_erase : ∀ i, 1 ≤ i → i ≤ 3 → (dmgIfT i).erase = dmgIfTC i
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl

/-- The re-annotated then-branch of block `i`. -/
def dmgU (i : Nat) (L : LoopAnn) : AnnStmt := annotateCStmt (dmgCfg L) (dmgIfTC i)

def dmgIfIA (i : Nat) (L : LoopAnn) : AnnStmt :=
  .ifStmt (.binary .ne (.arrow (.arrow (.var "s") "gzhead") (dmgFld i)) (.lit 0)) (dmgU i L) none
def dmgThenA (i : Nat) (L : LoopAnn) : AnnStmt := .block (dmgIfIA i L :: dmgRestI i)
def dmgBlkA (i : Nat) (L : LoopAnn) : AnnStmt :=
  .ifStmt (.binary .eq (.arrow (.var "s") "status") (dmgLit i)) (dmgThenA i L) none

def dmgAnn (L1 L2 L3 : LoopAnn) : List AnnStmt := [dmgBlk 0, dmgBlkA 1 L1, dmgBlkA 2 L2, dmgBlkA 3 L3, dmgBlk 4]

theorem dmg_blkA_erase (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (L : LoopAnn) :
    (dmgBlkA i L).erase = (dmgBlk i).erase := by
  rw [dmg_blk_eq i (by omega), dmg_thenI i hi1 (by omega), dmg_ifI_eq i hi1 hi3]
  simp only [dmgBlkA, dmgThenA, dmgIfIA, dmgU, AnnStmt.erase, AnnStmt.eraseList, erase_annotateCStmt,
    dmg_ifT_erase i hi1 hi3]

theorem dmg_ann_erase (L1 L2 L3 : LoopAnn) :
    AnnStmt.eraseList (dmgAnn L1 L2 L3) = AnnStmt.eraseList dmGzStmts := by
  rw [dmg_stmts]
  simp only [dmgAnn, List.cons_append, List.nil_append, AnnStmt.eraseList,
    dmg_blkA_erase 1 (by decide) (by decide), dmg_blkA_erase 2 (by decide) (by decide),
    dmg_blkA_erase 3 (by decide) (by decide)]

/-- The shared `DMGzStates` with the annotation existential. -/
def DMGzStatesE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ mm, DMGzPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    ∃ ann : List AnnStmt, AnnStmt.eraseList ann = AnnStmt.eraseList dmGzStmts ∧
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := fun s' => ∃ mm', DMDispPre prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) ann

theorem dmGzStatesE_of_shared {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hs : DMGzStates h userExt B) : DMGzStatesE h userExt B :=
  fun m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16 =>
    ⟨dmGzStmts, rfl, hs m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16⟩

/-- `DMGzStatesC` (local corrected premise `DMGzPreC`) with the annotation existential. -/
def DMGzStatesCE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    ∃ ann : List AnnStmt, AnnStmt.eraseList ann = AnnStmt.eraseList dmGzStmts ∧
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
        normal := fun s' => ∃ mm', DMDispPreC prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧
          s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) ann

theorem dmGzStatesE_of_CE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hc : DMGzStatesCE h userExt B)
    (hz : DMGzSymZero prog gEnv m0 os0) : DMGzStatesE h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hp
  exact hc m mc m3 os sb soff flush st lf dw
    ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ mm
    ⟨hp, fun _ _ _ => hz _ _ _ _ _ _ _ _ hp⟩

/-- The leading `if` of block `i` with the annotation `L`. -/
def DMGzIfVCA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (L : LoopAnn)
    (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness) : Prop :=
  DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some (dmgK i) →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { dmBlkK { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush st dw lf (i + 1) } with
        normal := fun s' => ∃ mm', DMGzIfOutG prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
          s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) [dmgIfIA i L]

/-- The re-annotated then-branch obligation of block `i` for a fixed `L` (all contexts). -/
def DMGzIfThenB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (L : LoopAnn)
    (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness) : Prop :=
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
      (dmS sb soff flush st lf mm os) (dmgU i L)

def DMGzBodyA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (L : LoopAnn)
    (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness) : Prop :=
  DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some (dmgK i) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
        normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush st dw lf (i + 1) }
      (dmS sb soff flush st lf mm os) (dmgThenA i L)

/-- Named obligation for block `i`: per context, an annotation `L` of the copy loop that makes the body VC hold. -/
def DMGzThenE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∃ L : LoopAnn, ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
      dmgNotIn prog mm dw (dmgL.take i) →
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) →
      vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
        { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1) }
        (dmS sb soff flush dw.stBid lf mm os) (dmgThenA i L)

theorem dmg_stepT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} (i : Nat) (hi : i < 5) (T : AnnStmt)
    (hb : ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmgNotIn prog mm dw (dmgL.take i) →
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) →
      vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
        { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1) }
        (dmS sb soff flush dw.stBid lf mm os) T)
    (mm : Mem) (hinv : DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf)
    (hnot : dmgNotIn prog mm dw (dmgL.take i)) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
        normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1) }
      (dmS sb soff flush dw.stBid lf mm os)
      [.ifStmt (.binary .eq (.arrow (.var "s") "status") (dmgLit i)) T none] := by
  obtain ⟨sv, hsv, hsvm⟩ := hinv.1.2.2.1.1.2.2.2.2.2.2.2.2.1
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  obtain ⟨suf, rad, sym, hl⟩ := dmg_lit i hi
  rw [hl]
  exact dmg_status_if h userExt B hsv hsvm (dmg_k_mem i hi) (fun e => hb mm hinv hnot (e ▸ hsv))
    (fun hne => ⟨mm, hinv, fun sv' hsv' => by
      rw [hsv] at hsv'; injection hsv' with e; subst e
      exact dmg_take_succ i hi sv (hnot sv hsv) hne, rfl⟩)

theorem dmGzIfVCA_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (L : LoopAnn) {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness}
    (hz : i < 3 → DMGzIdx0 prog gEnv m0 os0 i) (ht : DMGzIfThenB h userExt B i L m mc m3 os sb soff flush st lf dw) :
    DMGzIfVCA h userExt B i L m mc m3 os sb soff flush st lf dw := by
  intro hc mm hi hn hs
  have ht' := ht hc mm hi hn hs
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  show vcStmtListGen _ _ _ _ _ _ _ _ [.ifStmt (.binary .ne (.arrow (.arrow (.var "s") "gzhead") (dmgFld i))
    (.lit 0)) (dmgU i L) none]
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

theorem dmGzBodyI_ofA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i < 4)
    (L : LoopAnn) {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness}
    (hif : DMGzIfVCA h userExt B i L m mc m3 os sb soff flush st lf dw) (hst : DMGzStStepG prog gEnv m0 os0 i) :
    DMGzBodyA h userExt B i L m mc m3 os sb soff flush st lf dw := by
  intro hc mm hinv hn hs
  have hif' := hif hc mm hinv hn hs
  have hst' := hst m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨suf, rad, sym, hr⟩ := dmg_restI i hi1 hi3
  show vcStmtGen _ _ _ _ _ _ _ _ (.block (dmgIfIA i L :: dmgRestI i))
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk, hr, show ∀ a b : AnnStmt, [a, b] = [a] ++ [b] from fun _ _ => rfl]
  have hlab : ∀ lbl, AnnStmt.annHasLabelList lbl [dmgIfIA i L] = false := by
    intro lbl
    have e : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases e with rfl | rfl | rfl <;> rfl
  refine vcStmtListGen_append (J := fun s' => ∃ mm', DMGzIfOutG prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
      s' = dmS sb soff flush dw.stBid lf mm' os) hlab (fun _ => rfl) hif' ?_
  rintro s' ⟨mm', ho, rfl⟩
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  refine dmg_status_write h userExt B ho.1.1.2.2.1 (fun m' hmut hrd => ?_)
  show dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf (i + 1)
    ((dmS sb soff flush dw.stBid lf m' os).exitBlock 4 0)
  rw [dmg_exit]
  obtain ⟨hi', hn'⟩ := hst' mm' ho m' hmut hrd
  exact ⟨m', hi', hn', rfl⟩

/-- Named obligation: the then-branch of block `i` with a context-chosen annotation. -/
def DMGzIfThenE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∃ L : LoopAnn, ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    dmgNotIn prog mm dw (dmgL.take i) →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some (dmgK i) →
    ∀ hb ho fb fo, readField? prog.tags mm (.ptr st 0) "internal_state" "gzhead" = some (.ptr hb ho) →
    readField? prog.tags mm (.ptr hb ho) "gz_header_s" (dmgFld i) = some (.ptr fb fo) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { dmBlkK { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
          normal := dmgJ prog gEnv m0 os0 m3 os sb soff flush st dw lf (i + 1) } with
        normal := fun s' => ∃ mm', DMGzIfOutG prog gEnv m0 os0 m3 mm' os sb soff flush dw lf i ∧
          s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) (dmgU i L)

theorem dmGzThenE_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hz : i < 3 → DMGzIdx0 prog gEnv m0 os0 i) (ht : DMGzIfThenE h userExt B i) : DMGzThenE h userExt B i := by
  intro m mc m3 os sb soff flush st lf dw hc
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨L, hL⟩ := ht m mc m3 os sb soff flush st lf dw hc
  refine ⟨L, fun mm hi hn hs => ?_⟩
  have hb := dmGzBodyI_ofA h userExt B i hi1 (by omega) L (m := m) (mc := mc)
    (dmGzIfVCA_of h userExt B i hi1 hi3 L (m := m) (mc := mc) hz (fun _ => hL)) (dmGzStStepG_of h i hi1 hi3)
  subst hdw
  exact hb hc mm hi hn hs

theorem dmGzStatesCE_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (b0 : DMGzBody h userExt B 0) (b4 : DMGzBody h userExt B 4)
    (t1 : DMGzThenE h userExt B 1) (t2 : DMGzThenE h userExt B 2) (t3 : DMGzThenE h userExt B 3) :
    DMGzStatesCE h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc mm hp
  obtain ⟨L1, b1⟩ := t1 _ _ _ _ _ _ _ _ _ _ hc
  obtain ⟨L2, b2⟩ := t2 _ _ _ _ _ _ _ _ _ _ hc
  obtain ⟨L3, b3⟩ := t3 _ _ _ _ _ _ _ _ _ _ hc
  refine ⟨dmgAnn L1 L2 L3, dmg_ann_erase L1 L2 L3, ?_⟩
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  rw [show dmgAnn L1 L2 L3 = [dmgBlk 0] ++ ([dmgBlkA 1 L1] ++ ([dmgBlkA 2 L2] ++ ([dmgBlkA 3 L3] ++
    ([dmgBlk 4] ++ [])))) from rfl]
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 1)
    (fun _ => rfl) (fun _ => rfl) (dmg_step h userExt B 0 (by decide) (b0 _ _ _ _ _ _ _ _ _ _ hc) mm
      (dmgInv_of_pre hp) (fun _ _ => by simp [dmgL])) ?_
  rintro s' ⟨mm1, hi1, hn1, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 2)
    (fun _ => rfl) (fun _ => rfl) (dmg_stepT h userExt B 1 (by decide) _ b1 mm1 hi1 hn1) ?_
  rintro s' ⟨mm2, hi2, hn2, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 3)
    (fun _ => rfl) (fun _ => rfl) (dmg_stepT h userExt B 2 (by decide) _ b2 mm2 hi2 hn2) ?_
  rintro s' ⟨mm3, hi3, hn3, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 4)
    (fun _ => rfl) (fun _ => rfl) (dmg_stepT h userExt B 3 (by decide) _ b3 mm3 hi3 hn3) ?_
  rintro s' ⟨mm4, hi4, hn4, rfl⟩
  refine vcStmtListGen_append (J := dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 5)
    (fun _ => rfl) (fun _ => rfl) (dmg_step h userExt B 4 (by decide) (b4 _ _ _ _ _ _ _ _ _ _ hc) mm4 hi4 hn4) ?_
  rintro s' ⟨mm5, hi5, hn5, rfl⟩
  dsimp only [dmS]
  rw [vcStmtListGen_nil_mk]
  exact ⟨mm5, dmgDisp_of_inv hi5 hn5, rfl⟩

end Zlib.Proof.DeflateMainGz
