import Zlib.Proof.Deflate.Fill.WindowInsSeg

/-!
# `fill_window` assembly (`Zlib.Proof.DeflateFillWindowSpec`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Callee specifications available inside `fill_window`. -/
noncomputable def fwSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert
        (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
          (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)))
        (memsetSpec h.prog_fns_memset (zlibExt_memset_iff_dw userExt)))
      (slideHashSpec h userExt).spec)
    (readBufSpec h userExt).spec

/-- The annotated body of `fill_window` for a given insertion-loop invariant and measure. -/
def fwAnn (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  annotateCStmt (fwAnnCfg inv meas) deflateTU_fn_fill_window.body

theorem fwAnn_erase (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    (fwAnn inv meas).erase = deflateTU_fn_fill_window.body :=
  erase_annotateCStmt _ _

/-- `fillWindowSpec` from the body verification condition `hvc`. -/
noncomputable def fillWindowSpecOfVc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (hvc : vcFn prog zlibPointerConfig (fwSpecs h userExt) deflateTU_fn_fill_window (fwAnn inv meas)
      (FillWindowPre' prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (fwSpecs h userExt)
    deflateTU_fn_fill_window (fwAnn inv meas)
    (FillWindowPre' prog gEnv m0 os0)
    (FillWindowPostStrong prog gEnv m0 os0)
    h.prog_fns_fill_window (fwAnn_erase inv meas)
    (fun p hp => by simp [deflateTU_fn_fill_window] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hpo => hpo.1.1.1⟩)
    fillWindowStrong_post_ext
    fillWindow_pre_mono
    fillWindowStrong_post_stack
    fillWindowStrong_post_drop
    hvc

theorem fwSpecs_memcpy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (fwSpecs h userExt).toContracts "memcpy" =
      some (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).toCallContract := by
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ (readBufSpec h userExt).spec "memcpy") = _
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(readBufSpec h userExt).sym_eq]; decide)]
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ (slideHashSpec h userExt).spec "memcpy") = _
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(slideHashSpec h userExt).sym_eq]; decide)]
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _
    (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)) "memcpy") = _
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show "memcpy" ≠ "memset"; decide)]
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _
    (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt))
    (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).sym) = _
  rw [Zlib.Proof.SpecEnv.insert_self]; rfl

theorem fwSpecs_memset {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (fwSpecs h userExt).toContracts "memset" =
      some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract := by
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ (readBufSpec h userExt).spec "memset") = _
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(readBufSpec h userExt).sym_eq]; decide)]
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ (slideHashSpec h userExt).spec "memset") = _
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(slideHashSpec h userExt).sym_eq]; decide)]
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _
    (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt))
    (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).sym) = _
  rw [Zlib.Proof.SpecEnv.insert_self]; rfl

theorem fwSpecs_slide_hash {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (fwSpecs h userExt).toContracts "slide_hash" = some (slideHashSpec h userExt).spec.toCallContract := by
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ (readBufSpec h userExt).spec "slide_hash") = _
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(readBufSpec h userExt).sym_eq]; decide)]
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ (slideHashSpec h userExt).spec
    (slideHashSpec h userExt).spec.sym) = _
  rw [Zlib.Proof.SpecEnv.insert_self]; rfl

theorem fwSpecs_read_buf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (fwSpecs h userExt).toContracts "read_buf" = some (readBufSpec h userExt).spec.toCallContract := by
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ (readBufSpec h userExt).spec
    (readBufSpec h userExt).spec.sym) = _
  rw [Zlib.Proof.SpecEnv.insert_self]; rfl

/-- The annotated `[do { ... } while (...); if (s->high_water < s->window_size) { ... }]` tail of the body. -/
def fwLoopAndTail (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  match deflateTU_fn_fill_window.body with
  | .block (_ :: _ :: _ :: rest) => (annotateCStmtListAux (fwAnnCfg inv meas) 0 0 rest).1
  | _ => []

/-- Function-level continuation of `fill_window` (inside the body block over the parameter `s`). -/
def fwPostK (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (dw : DeflateWitness) : ContPost where
  normal := fun s' => FillWindowPostStrong prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void
    (s'.exitBlock 1 0).exitFn (s'.exitBlock 1 0).os
  onBreak := fun _ => False
  onContinue := fun _ => False
  onReturn := fun rv m' os' => FillWindowPostStrong prog gEnv m0 os0 m os [.ptr dw.stBid 0] rv m' os'
  onGoto := fun _ _ => False

/-- Remaining verification condition after the function entry and the three declarations. -/
def FwLoopVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (contracts : ContractEnv) (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : Prop :=
  ∀ m os (dw : DeflateWitness) (wsize : Nat),
    FillWindowPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0] →
    (∃ strmPtr, DeflateWindowInv' prog.tags gEnv m strmPtr dw) →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void (fwPostK prog gEnv m0 os0 m os dw)
      (SymState.mk (fwRegs (.int .u32 (BitVec.ofNat 32 wsize)) .undef .undef dw.stBid) [] m os)
      (fwLoopAndTail inv meas)

def fwDoBodyC : CStmt :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, .doWhileStmt b _, _] => b
  | _ => .nop

def fwCond : CExpr :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, .doWhileStmt _ c, _] => c
  | _ => .lit 0 .i32 .none .dec none

def fwBodyAnn (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  (annotateCStmtAux (fwAnnCfg inv meas) 1 0 fwDoBodyC).1

def fwTailList (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  (fwLoopAndTail inv meas).tail

/-- Continuation of the outer loop body: the `do`-condition must be false and the tail follows. -/
def fwAfterK (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (dw : DeflateWitness) (contracts : ContractEnv)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : ContPost where
  normal := fun s2 => vcExprR prog zlibPointerConfig contracts gEnv s2 [] [] fwCond fun vc _ s3 _ _ =>
    vcBranch vc False
      (vcStmtListGen true prog zlibPointerConfig contracts gEnv .void (fwPostK prog gEnv m0 os0 m os dw) s3
        (fwTailList inv meas))
  onBreak := fun s2 =>
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void (fwPostK prog gEnv m0 os0 m os dw) s2
      (fwTailList inv meas)
  onContinue := fun s2 => vcExprR prog zlibPointerConfig contracts gEnv s2 [] [] fwCond fun vc _ s3 _ _ =>
    vcBranch vc False
      (vcStmtListGen true prog zlibPointerConfig contracts gEnv .void (fwPostK prog gEnv m0 os0 m os dw) s3
        (fwTailList inv meas))
  onReturn := (fwPostK prog gEnv m0 os0 m os dw).onReturn
  onGoto := fun _ _ => False

/-- Remaining verification condition for one pass of the outer `do`-loop body. -/
def FwBodyVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (contracts : ContractEnv) (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : Prop :=
  ∀ m os (dw : DeflateWitness) (wsize : Nat),
    FillWindowPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0] →
    (∃ strmPtr, DeflateWindowInv' prog.tags gEnv m strmPtr dw) →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    vcStmtGen true prog zlibPointerConfig contracts gEnv .void (fwAfterK prog gEnv m0 os0 m os dw contracts inv meas)
      (SymState.mk (fwRegs (.int .u32 (BitVec.ofNat 32 wsize)) .undef .undef dw.stBid) [] m os)
      (fwBodyAnn inv meas)

theorem fw_vcBranch_mono {v : Val} {Kt1 Kf1 Kt2 Kf2 : Prop}
    (ht : Kt1 → Kt2) (hf : Kf1 → Kf2) (h : vcBranch v Kt1 Kf1) : vcBranch v Kt2 Kf2 := by
  unfold vcBranch at h ⊢
  cases hvt : vcTruthy v with
  | none => simp [hvt] at h
  | some P =>
    simp only [hvt] at h ⊢
    exact ⟨fun hp => ht (h.1 hp), fun hnp => hf (h.2 hnp)⟩

/-- Closing the outer `do`-loop: its invariant is `s1 = s0` and the body runs once. -/
theorem fwLoopVC_of_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hb : FwBodyVC prog gEnv m0 os0 contracts inv meas) :
    FwLoopVC prog gEnv m0 os0 contracts inv meas := by
  intro m os dw wsize hpre hwin hws
  have hb' := hb m os dw wsize hpre hwin hws
  have hlist : fwLoopAndTail inv meas =
      AnnStmt.doWhileLoop (fwBodyAnn inv meas) fwCond fwOuterInv (fun _ => 0) :: fwTailList inv meas := rfl
  obtain ⟨t1, tl, htl⟩ : ∃ t1 tl, fwTailList inv meas = t1 :: tl := ⟨_, _, rfl⟩
  rw [hlist, htl]
  rw [vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  simp only [↓reduceIte]
  refine ⟨⟨rfl, rfl⟩, fun n s1 hinv => ?_⟩
  obtain ⟨rfl, rfl⟩ := hinv
  refine vcStmtGen_mono ⟨?_, ?_, ?_, ?_, ?_⟩ hb'
  · intro s2 h2
    exact vcExprR_mono (fun vc _ s3 _ _ hbr => fw_vcBranch_mono (fun hf => hf.elim) (fun h3 => htl ▸ h3) hbr) h2
  · intro s2 h2; exact htl ▸ h2
  · intro s2 h2
    exact vcExprR_mono (fun vc _ s3 _ _ hbr => fw_vcBranch_mono (fun hf => hf.elim) (fun h3 => htl ▸ h3) hbr) h2
  · intro v m' os' h2; exact h2
  · intro lbl s2 h2; exact h2.elim

/-- Statements 3–6 of the outer loop body remain to be verified at memory `mX` with `more` known. -/
def FwRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (dw : DeflateWitness) (contracts : ContractEnv) (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (wsize more : Nat) (mX : Mem) (osX : OSState) : Prop :=
  vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
    (fwBlkK (fwAfterK prog gEnv m0 os0 m os dw contracts inv meas))
    (SymState.mk (fwRegs (.int .u32 (BitVec.ofNat 32 wsize)) (.int .u32 (BitVec.ofNat 32 more)) .undef dw.stBid)
      [] mX osX)
    [fwS3, fwS4, fwS5, fwS6 inv meas]

/-- Obligations for the trailing `high_water` block at memory `m1`. -/
def FwTailLeaves {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (m : Mem) (os : OSState) (dw : DeflateWitness)
    (vws vmore vn : Val) (m1 : Mem) (os1 : OSState) : Prop :=
  ∃ (vals : FieldVals) (strstart look hw winSize : Nat) (wblk : Block),
    StructAt prog.tags m1 dw.stBid 0 internalStateSchema true vals ∧
    vals "high_water" = some (.int .u64 (BitVec.ofNat 64 hw)) ∧
    vals "window_size" = some (.int .u64 (BitVec.ofNat 64 winSize)) ∧
    vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) ∧
    vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) ∧
    vals "window" = some (.ptr dw.winBid 0) ∧
    strstart + look ≤ winSize ∧ hw ≤ winSize ∧ winSize ≤ 65536 ∧
    m1.blocks dw.winBid = some wblk ∧ wblk.perm = .rw ∧ winSize ≤ wblk.size ∧ dw.stBid ≠ dw.winBid ∧
    (fwHighWater winSize (strstart + look) hw = hw →
      (fwPostK prog gEnv m0 os0 m os dw).normal (SymState.mk (fwRegs vws vmore vn dw.stBid) [] m1 os1)) ∧
    (hw < winSize → hw < strstart + look + 258 →
      ∀ m2 m3 wblk2, m1.nextBlock ≤ m2.nextBlock →
      (∀ x, x ≠ dw.winBid → m2.blocks x = m1.blocks x) →
      m2.blocks dw.winBid = some wblk2 →
      BlockWrittenAt wblk wblk2 (Int64.ofInt ((fwZeroRange winSize (strstart + look) hw).1 : Int))
        (List.replicate (fwZeroRange winSize (strstart + look) hw).2 (.byte 0)) →
      SymHeap1B prog.tags m2 os1 m3 os1 dw.stBid 0 internalStateSchema
        (vals.set "high_water" (.int .u64 (BitVec.ofNat 64 (fwHighWater winSize (strstart + look) hw))))
        ["high_water"] →
      (fwPostK prog gEnv m0 os0 m os dw).normal (SymState.mk (fwRegs vws vmore vn dw.stBid) [] m3 os1))

/-- Obligations for the hash-insert block (statement 6) after `read_buf`. -/
def FwInsLeaves {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness) (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (wsize more : Nat) (r : BitVec 32) (mL : Mem) (osL : OSState) (valsL : FieldVals) (strstart lookL : Nat) : Prop :=
  ∃ (ins hsh hm : Nat) (wblk : Block),
    valsL "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
    valsL "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧ hsh ≤ 16 ∧ hm < 2 ^ 32 ∧
    valsL "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) ∧
    ins ≤ strstart ∧ strstart + lookL ≤ 65536 ∧
    mL.blocks dw.winBid = some wblk ∧ strstart + lookL ≤ wblk.size ∧
    (∀ j < strstart + lookL, ∃ u : UInt8, wblk.bytes j = .byte u) ∧ dw.stBid ≠ dw.winBid ∧
    (lookL + ins < 3 →
      ∃ (sb : BlockId) (soff : Int64) (valsS : FieldVals) (availIn : Nat),
        StructAt prog.tags mL sb soff zStreamSchema true valsS ∧
        valsL "strm" = some (.ptr sb soff) ∧
        valsS "avail_in" = some (.int .u32 (BitVec.ofNat 32 availIn)) ∧
        lookL < 2 ^ 32 ∧ availIn < 2 ^ 32 ∧ (262 ≤ lookL ∨ availIn = 0) ∧
        FwTailLeaves h m os dw (.int .u32 (BitVec.ofNat 32 wsize)) (.int .u32 (BitVec.ofNat 32 more)) (.int .u32 r)
          mL osL) ∧
    (3 ≤ lookL + ins → ∀ mA (b0 : BitVec 8) (H : BitVec 32), H.toNat ≤ hm →
      SymHeap1B prog.tags mL osL mA osL dw.stBid 0 internalStateSchema
        ((valsL.set "ins_h" (.int .u32 (BitVec.ofNat 32 b0.toNat))).set "ins_h" (.int .u32 H))
        ["ins_h", "ins_h"] →
      vcStmtGen true prog zlibPointerConfig (fwSpecs h userExt).toContracts gEnv .void
        (fwBlkK (fwBlkK (fwAfterK prog gEnv m0 os0 m os dw (fwSpecs h userExt).toContracts inv meas)))
        (SymState.mk (fwStrRegs (strstart - ins) (.int .u32 (BitVec.ofNat 32 wsize))
          (.int .u32 (BitVec.ofNat 32 more)) (.int .u32 r) dw.stBid) [] mA osL)
        (annotateCStmtAux (fwAnnCfg inv meas) 1 1 fwInsWhileC).1)

/-- Obligations for statements 3–6 (`avail_in` break, `read_buf`, `lookahead += n`, hash insert). -/
def FwRestLeaves {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness) (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (wsize more : Nat) (mX : Mem) (osX : OSState) : Prop :=
  ∃ (sb : BlockId) (soff : Int64) (vals valsS : FieldVals) (strstart look availIn : Nat) (wblk : Block),
    StructAt prog.tags mX dw.stBid 0 internalStateSchema true vals ∧
    StructAt prog.tags mX sb soff zStreamSchema true valsS ∧
    vals "strm" = some (.ptr sb soff) ∧
    vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) ∧
    vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) ∧
    vals "window" = some (.ptr dw.winBid 0) ∧
    valsS "avail_in" = some (.int .u32 (BitVec.ofNat 32 availIn)) ∧
    availIn < 2 ^ 32 ∧ strstart + look ≤ 65536 ∧ more < 2 ^ 32 ∧
    mX.blocks dw.winBid = some wblk ∧ strstart + look ≤ wblk.size ∧
    (availIn = 0 →
      FwTailLeaves h m os dw (.int .u32 (BitVec.ofNat 32 wsize)) (.int .u32 (BitVec.ofNat 32 more)) .undef mX osX) ∧
    (availIn ≠ 0 →
      ReadBufPre' prog gEnv m0 os0 mX osX
        [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
          .int .u32 (BitVec.ofNat 32 more)] ∧
      ∀ m' os' (r : BitVec 32),
        FrozenReadBufPost' prog gEnv m0 os0 mX osX
          [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
            .int .u32 (BitVec.ofNat 32 more)] (.int .u32 r) m' os' →
        m'.blocks dw.stBid = mX.blocks dw.stBid ∧
        ∀ mL, SymHeap1B prog.tags m' os' mL os' dw.stBid 0 internalStateSchema
            (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) ["lookahead"] →
          FwInsLeaves h userExt m os dw inv meas wsize more r mL os'
            (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) strstart (look + r.toNat))

theorem fwTail_of_leaves {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {m : Mem} {os : OSState}
    {dw : DeflateWitness} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {vws vmore vn : Val} {m1 : Mem} {os1 : OSState}
    (hl : FwTailLeaves h m os dw vws vmore vn m1 os1) :
    vcStmtListGen true prog zlibPointerConfig (fwSpecs h userExt).toContracts gEnv .void
      (fwPostK prog gEnv m0 os0 m os dw) (SymState.mk (fwRegs vws vmore vn dw.stBid) [] m1 os1)
      (fwTailList inv meas) := by
  obtain ⟨vals, strstart, look, hw, winSize, wblk, hs, hv_hw, hv_ws, hv_ss, hv_lk, hv_win, hfit, hhw, hws,
    hwb, hwperm, hwsz, hne, hk0, hk1⟩ := hl
  have htl : fwTailList inv meas = [fwTailAnn] := rfl
  rw [htl, vcStmtListGen_singleton_mk]
  have shb : SymHeap1B prog.tags m1 os1 m1 os1 dw.stBid 0 internalStateSchema vals [] := SymHeap1B.init hs
  exact fw_tail_vc h userExt (fwSpecs_memset h userExt) shb hv_hw hv_ws hv_ss hv_lk hv_win hfit hhw hws
    hwb hwperm hwsz hne hk0 hk1

/-- The `break` exit of the outer loop body reaches the tail. -/
theorem fwBreak_of_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {m : Mem} {os : OSState}
    {dw : DeflateWitness} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {vws vmore vn : Val} {m1 : Mem} {os1 : OSState}
    (hl : FwTailLeaves h m os dw vws vmore vn m1 os1) :
    (fwBlkK (fwAfterK prog gEnv m0 os0 m os dw (fwSpecs h userExt).toContracts inv meas)).onBreak
      (SymState.mk (fwRegs vws vmore vn dw.stBid) [] m1 os1) :=
  fwTail_of_leaves h userExt hl

theorem fw_v262 :
    valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits
      (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 258)) +
        BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3)))) +
      BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1))))) = 262 := by
  decide

/-- The outer `do`-condition `lookahead < MIN_LOOKAHEAD && strm->avail_in != 0` is false. -/
theorem fwCond_false {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {dw : DeflateWitness} {contracts : ContractEnv}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {vws vmore vn : Val} {mL : Mem} {osL : OSState} {sb : BlockId} {soff : Int64}
    {vals valsS : FieldVals} {look availIn : Nat}
    (hs : StructAt prog.tags mL dw.stBid 0 internalStateSchema true vals)
    (hsS : StructAt prog.tags mL sb soff zStreamSchema true valsS)
    (hv_strm : vals "strm" = some (.ptr sb soff))
    (hv_lk : vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)))
    (hvS_ai : valsS "avail_in" = some (.int .u32 (BitVec.ofNat 32 availIn)))
    (hlk32 : look < 2 ^ 32) (hai32 : availIn < 2 ^ 32)
    (hcond : 262 ≤ look ∨ availIn = 0)
    (htail : vcStmtListGen true prog zlibPointerConfig contracts gEnv .void (fwPostK prog gEnv m0 os0 m os dw)
      (SymState.mk (fwRegs vws vmore vn dw.stBid) [] mL osL) (fwTailList inv meas)) :
    (fwBlkK (fwAfterK prog gEnv m0 os0 m os dw contracts inv meas)).normal
      (SymState.mk (fwRegs vws vmore vn dw.stBid) [] mL osL) := by
  have shb : SymHeap1B prog.tags mL osL mL osL dw.stBid 0 internalStateSchema vals [] := SymHeap1B.init hs
  dsimp only [fwBlkK, fwAfterK, fwCond, deflateTU_fn_fill_window]
  simp only [symState_exitBlock_mk, fwRegs, List.length, List.drop, List.take, List.map, freeStack_nil,
    Nat.sub_self]
  rw [vcExprR_logAnd_mk, vcExprR_binary_mk]
  shb_read_fld shb
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, Sem.ofIntCast, fw_ua_i32_i32, fw_ua_u32_i32]
  refine ⟨fun _ => by decide, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, Sem.ofIntCast, fw_ua_i32_i32, fw_ua_u32_i32]
  refine ⟨fun _ => by decide, ?_⟩
  refine ⟨trivial, ?_⟩
  erw [fw_valIntNum_u32 hlk32, fw_v262]
  refine fw_branch_ite (fun hlt => ?_) (fun _ => ?_)
  · have hai0 : availIn = 0 := by
      rcases hcond with h1 | h1
      · simp [Sem.cmpOrd] at hlt; omega
      · exact h1
    subst hai0
    rw [vcExprR_binary_mk]
    refine fw_vcExprR_strm_fld (by reg_lookup_tac) shb hv_strm hsS (by deflate_schema_field_tac) (by decide) hvS_ai ?_
    rw [vcExprR_lit_mk]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, Sem.ofIntCast, fw_ua_u32_i32]
    refine ⟨trivial, ?_⟩
    erw [fw_valIntNum_u32 (by decide : (0 : Nat) < 2 ^ 32)]
    refine fw_branch_ite (fun hne => absurd hne (by decide)) (fun _ => ?_)
    rw [vcBranch_int]
    exact ⟨fun h0 => absurd rfl h0, fun _ => htail⟩
  · rw [vcBranch_int]
    exact ⟨fun h0 => absurd rfl h0, fun _ => htail⟩

theorem fwRest_of_leaves {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {m : Mem} {os : OSState}
    {dw : DeflateWitness} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {wsize more : Nat} {mX : Mem} {osX : OSState}
    (hl : FwRestLeaves h userExt m os dw inv meas wsize more mX osX) :
    FwRest prog gEnv m0 os0 m os dw (fwSpecs h userExt).toContracts inv meas wsize more mX osX := by
  obtain ⟨sb, soff, vals, valsS, strstart, look, availIn, wblk, hs, hsS, hv_strm, hv_ss, hv_lk, hv_win, hvS_ai,
    hai32, hfit, hmore32, hwb, hwsz, hk_brk, hk_rd⟩ := hl
  unfold FwRest
  refine fw_read_vc h userExt (fwSpecs_read_buf h userExt) (SymHeap1B.init hs) hsS hv_strm hv_ss hv_lk hv_win hvS_ai
    hai32 hfit hmore32 hwb hwsz (fun h0 => fwBreak_of_tail h userExt (hk_brk h0)) (fun hne => ⟨(hk_rd hne).1, fun m' os' r hpo => ⟨((hk_rd hne).2 m' os' r hpo).1,
      fun mL shbL => ?_⟩⟩)
  obtain ⟨ins, hsh, hm, wblkL, hv_sh, hv_hm, hsh16, hm32, hv_ins, hins, hfitL, hwbL, hwszL, hwinitL, hne', hk_skip,
    hloop⟩ := ((hk_rd hne).2 m' os' r hpo).2 mL shbL
  rw [vcStmtListGen_singleton_mk]
  exact fw_ins_pre_vc shbL.sh.sAt hv_sh hv_hm hsh16 hm32
    (by rw [FieldVals.set_ne _ _ (by decide)]; exact hv_ss) (FieldVals.set_self _ _ _) hv_ins
    (by rw [FieldVals.set_ne _ _ (by decide)]; exact hv_win) hins hfitL hwbL hwszL hwinitL hne'
    (fun hlt => by
      obtain ⟨sb', soff', valsS', ai', hsS', hv_strm', hvS', hlk32', hai32', hcond', htl'⟩ := hk_skip hlt
      exact fwCond_false shbL.sh.sAt hsS' hv_strm' (FieldVals.set_self _ _ _) hvS' hlk32' hai32' hcond'
        (fwTail_of_leaves h userExt htl'))
    hloop

/-- Entry facts and window-slide obligations for one pass of the outer loop body. -/
def FwEntryLeaves {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : Prop :=
  ∀ m os (dw : DeflateWitness) (wsize : Nat),
    FillWindowPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0] →
    (∃ strmPtr, DeflateWindowInv' prog.tags gEnv m strmPtr dw) →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    ∃ (vals : FieldVals) (strstart look ins : Nat) (msv : BitVec 32) (bks : Int) (wblk : Block),
      StructAt prog.tags m dw.stBid 0 internalStateSchema true vals ∧
      vals "window_size" = some (.int .u64 (BitVec.ofNat 64 (2 * wsize))) ∧
      vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) ∧
      vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) ∧
      vals "w_size" = some (.int .u32 (BitVec.ofNat 32 wsize)) ∧
      vals "window" = some (.ptr dw.winBid 0) ∧
      vals "match_start" = some (.int .u32 msv) ∧
      vals "block_start" = some (.int .i64 (BitVec.ofInt 64 bks)) ∧
      vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) ∧
      512 ≤ wsize ∧ wsize ≤ 32768 ∧ strstart + look ≤ 2 * wsize ∧
      ins ≤ strstart ∧ bks ≤ strstart ∧ -(2 ^ 40 : Int) ≤ bks ∧
      m.blocks dw.winBid = some wblk ∧ wblk.perm = .rw ∧ 2 * wsize ≤ wblk.size ∧ dw.stBid ≠ dw.winBid ∧
      (strstart < wsize + (wsize - 262) →
        FwRestLeaves h userExt m os dw inv meas wsize (2 * wsize - look - strstart) m os) ∧
      (wsize + (wsize - 262) ≤ strstart →
        ∀ m1 wblk1 m2 vals2 w2, m.nextBlock ≤ m1.nextBlock →
        (∀ x, x ≠ dw.winBid → m1.blocks x = m.blocks x) →
        m1.blocks dw.winBid = some wblk1 →
        BlockWrittenAt wblk wblk1 0
          ((List.range (strstart + look - wsize)).map fun i => wblk.bytes (wsize + i)) →
        SymHeap1B prog.tags m1 os m2 os dw.stBid 0 internalStateSchema vals2 w2 →
        (∀ f, f ∉ (["match_start", "strstart", "block_start", "insert"] : List String) → vals2 f = vals f) →
        vals2 "match_start" = some (.int .u32 (msv - BitVec.ofNat 32 wsize)) →
        vals2 "strstart" = some (.int .u32 (BitVec.ofNat 32 (strstart - wsize))) →
        vals2 "block_start" = some (.int .i64 (BitVec.ofInt 64 bks - BitVec.ofInt 64 (wsize : Int))) →
        vals2 "insert" = some (.int .u32 (BitVec.ofNat 32 (min ins (strstart - wsize)))) →
        (∀ x ∈ w2, x ∈ (["match_start", "strstart", "block_start", "insert"] : List String)) →
        SlideHashPre' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] ∧
        ∀ m3, FrozenSlideHashPost' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] .void m3 os →
          FwRestLeaves h userExt m os dw inv meas wsize (2 * wsize - look - (strstart - wsize)) m3 os)

/-- Statements 0–2 of the outer loop body (`more`, the dead `sizeof` branch, the window slide). -/
theorem fwBodyVC_of_leaves {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (hl : FwEntryLeaves h userExt inv meas) :
    FwBodyVC prog gEnv m0 os0 (fwSpecs h userExt).toContracts inv meas := by
  intro m os dw wsize hpre hwin hws
  obtain ⟨vals, strstart, look, ins, msv, bks, wblk, hs, hv_wsz, hv_ss, hv_lk, hv_ws, hv_win, hv_ms, hv_bs,
    hv_ins, hw_lo, hw_hi, hfit, hins, hbks, hbks_lo, hwb, hwperm, hwsz, hne, hk_no, hk_sl⟩ :=
    hl m os dw wsize hpre hwin hws
  have hbody : fwBodyAnn inv meas = .block [fwS0, fwS1, fwS2, fwS3, fwS4, fwS5, fwS6 inv meas] := rfl
  rw [hbody, vcStmtGen_block_cons_mk]
  have shb : SymHeap1B prog.tags m os m os dw.stBid 0 internalStateSchema vals [] := SymHeap1B.init hs
  refine fw_more_vc (r1 := fwS2) shb hv_wsz hv_ss hv_lk (by omega) (by omega) ?_
  exact fw_slide_vc h userExt (fwSpecs_memcpy h userExt) (fwSpecs_slide_hash h userExt) shb hv_ss hv_ws hv_win
    hv_ms hv_bs hv_ins hw_lo hw_hi hfit hins hbks hbks_lo hwb hwperm hwsz hne
    (fun hno => fwRest_of_leaves h userExt (hk_no hno))
    (fun hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 =>
      ⟨(hk_sl hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11).1, fun m3 hpo =>
        fwRest_of_leaves h userExt ((hk_sl hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11).2 m3 hpo)⟩)

theorem fillWindow_vcFn_entry {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (hloop : FwLoopVC prog gEnv m0 os0 (fwSpecs h userExt).toContracts inv meas) :
    vcFn prog zlibPointerConfig (fwSpecs h userExt) deflateTU_fn_fill_window (fwAnn inv meas)
      (FillWindowPre' prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os args _ _ hpre
  have hpre' := hpre
  rcases hpre' with ⟨hlib, sPtr, strmPtr, sb, soff, dw, nextIn, availIn, look, rfl, rfl, rfl, htc, hwin,
    ⟨ti, r_ti⟩, hsb_not, r_lk, hlk, r_ni, r_ai, hin_or⟩
  have hok_d := internalStateLayoutOK_of_init h
  rcases hwin.1 with ⟨hnd, hst_rw, _, _, _, _, _, r_strm, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨wbits, wsize, wmask, winSize, r_wb, r_ws, r_wm, r_wsz, _⟩
  obtain ⟨hws_lt32, hws_rv⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ws
  have hs0 := (DeflateStateInvCore.to_structAt_empty h hwin.1).withField (fld := "w_size")
    (by deflate_schema_field_tac) (by exact hws_rv)
  dsimp only [fwAnn, fwAnnCfg, deflateTU_fn_fill_window, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  try simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [← sizeofTy_unqual, ← alignofTy_unqual, CTy.unqual, ptrDiffLimit_val, list_lookup_nil]
  refine ⟨by simp only [CTy.unqual, sizeofTy_int]; decide, by simp only [CTy.unqual, alignofTy_int]; decide,
    trivial, ?_⟩
  try rw [contPost_normal_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [← sizeofTy_unqual, ← alignofTy_unqual, CTy.unqual, ptrDiffLimit_val, list_lookup_nil]
  refine ⟨by simp only [CTy.unqual, sizeofTy_int]; decide, by simp only [CTy.unqual, alignofTy_int]; decide,
    trivial, ?_⟩
  try rw [contPost_normal_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  apply sh1_vcExprR_arrow hs0
  focus reg_lookup_tac
  focus decide
  focus decide
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _ hp; cases hp)
  focus vc_field_vals_tac
  have hws_mod : (wsize : Int) % 4294967296 = wsize := Int.emod_eq_of_lt (by omega) (by omega)
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat 32 wsize)) ?_ ?_
  · simp [vcPureCast?, CTy.stripConst, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
      IntKind.bits, valIntNum, hws_mod, BitVec.ofInt_natCast]
  simp only [← sizeofTy_unqual, ← alignofTy_unqual, CTy.unqual, ptrDiffLimit_val, list_lookup_nil]
  refine ⟨by simp only [CTy.unqual, sizeofTy_int]; decide, by simp only [CTy.unqual, alignofTy_int]; decide,
    trivial, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  exact hloop m os dw wsize hpre ⟨_, hwin⟩ r_ws

/-- `fillWindowSpec` modulo the loop-and-tail verification condition `FwLoopVC`. -/
noncomputable def fillWindowSpecOfLoop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (hloop : FwLoopVC prog gEnv m0 os0 (fwSpecs h userExt).toContracts inv meas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpecOfVc h userExt inv meas (fillWindow_vcFn_entry h userExt inv meas hloop)

/-- The window-slide branch obligations of `FwEntryLeaves`, for given entry data. -/
def FwEntryObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (wsize : Nat)
    (vals : FieldVals) (strstart look ins : Nat) (msv : BitVec 32) (bks : Int) (wblk : Block) : Prop :=
  (strstart < wsize + (wsize - 262) →
    FwRestLeaves h userExt m os dw inv meas wsize (2 * wsize - look - strstart) m os) ∧
  (wsize + (wsize - 262) ≤ strstart →
    ∀ m1 wblk1 m2 vals2 w2, m.nextBlock ≤ m1.nextBlock →
    (∀ x, x ≠ dw.winBid → m1.blocks x = m.blocks x) →
    m1.blocks dw.winBid = some wblk1 →
    BlockWrittenAt wblk wblk1 0
      ((List.range (strstart + look - wsize)).map fun i => wblk.bytes (wsize + i)) →
    SymHeap1B prog.tags m1 os m2 os dw.stBid 0 internalStateSchema vals2 w2 →
    (∀ f, f ∉ (["match_start", "strstart", "block_start", "insert"] : List String) → vals2 f = vals f) →
    vals2 "match_start" = some (.int .u32 (msv - BitVec.ofNat 32 wsize)) →
    vals2 "strstart" = some (.int .u32 (BitVec.ofNat 32 (strstart - wsize))) →
    vals2 "block_start" = some (.int .i64 (BitVec.ofInt 64 bks - BitVec.ofInt 64 (wsize : Int))) →
    vals2 "insert" = some (.int .u32 (BitVec.ofNat 32 (min ins (strstart - wsize)))) →
    (∀ x ∈ w2, x ∈ (["match_start", "strstart", "block_start", "insert"] : List String)) →
    SlideHashPre' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] ∧
    ∀ m3, FrozenSlideHashPost' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] .void m3 os →
      FwRestLeaves h userExt m os dw inv meas wsize (2 * wsize - look - (strstart - wsize)) m3 os)

/-- Entry facts are extracted from `DeflateWindowInv'`; only the slide-branch obligations remain. -/
theorem fwEntryLeaves_of_obl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (hobl : ∀ m os (dw : DeflateWitness) (strmPtr : Val) (wsize : Nat) (vals : FieldVals)
      (strstart look ins matchStart : Nat) (bks : Int) (wblk : Block),
      FillWindowPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0] →
      DeflateWindowInv' prog.tags gEnv m strmPtr dw →
      StructAt prog.tags m dw.stBid 0 internalStateSchema true vals →
      vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) →
      vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) →
      vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) →
      vals "w_size" = some (.int .u32 (BitVec.ofNat 32 wsize)) →
      wsize ≤ 32768 →
      (∃ hsize : Nat, hsize ≤ 65536 ∧ vals "hash_size" = some (.int .u32 (BitVec.ofNat 32 hsize))) →
      vals "prev" = some (.ptr dw.prevBid 0) →
      vals "head" = some (.ptr dw.headBid 0) →
      m.blocks dw.winBid = some wblk →
      (readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_start" = some matchStart ∧
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks) →
      FwEntryObl h userExt inv meas m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FwEntryLeaves h userExt inv meas := by
  intro m os dw wsize hpre ⟨strmPtr, hwin⟩ hws
  have hok_d := internalStateLayoutOK_of_init h
  rcases hwin.1 with ⟨hnd, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨wbits, wsize', wmask, winSize, _, r_ws', _, r_wsz, h9, h15, hws_eq, _, hwinsz, r_win, hwin_rw,
    r_prev, _, _, _, hhash, hgrp⟩
  rcases hhash with ⟨_, hbits, hsize, _, _, _, _, _, r_hs, _, _, _, h16, hhs_eq, _, _, _, _, r_head, _⟩
  rcases hgrp with ⟨blockStart, _, _, _, strstart, matchStart, lookahead, _, _, _, _, _, insert, _, _, _,
    r_bs, _, _, _, r_ss, r_ms, r_lk, _, _, _, _, _, r_ins, _, _, hins_le, hfit, _, _, hbs0, hbs30, _⟩
  have hwseq : wsize' = wsize := Option.some.inj (r_ws'.symm.trans hws)
  subst hwseq
  rcases hwin_rw with ⟨wblk, hwb, _, hwperm, hwsz, _⟩
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have hne : dw.stBid ≠ dw.winBid := hnd'.1.1
  obtain ⟨_, rv_wsz⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) (by rfl) r_wsz
  obtain ⟨_, rv_ss⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ss
  obtain ⟨_, rv_lk⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_lk
  obtain ⟨_, rv_ws⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) hws
  obtain ⟨_, rv_ms⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ms
  obtain ⟨_, rv_ins⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ins
  obtain ⟨_, _, rv_bs⟩ := readVal_i64_of_readIntField?_dw hok_d rfl (by deflate_schema_field_tac) (by rfl) r_bs
  have rv_win := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_win
  have rv_pv := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_prev
  have rv_hd := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_head
  obtain ⟨_, rv_hs⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_hs
  have hs := ((DeflateStateInvCore.to_structAt_empty h hwin.1).withField (fld := "window_size")
      (by deflate_schema_field_tac) (by exact rv_wsz)
    |>.withField (fld := "strstart") (by deflate_schema_field_tac) (by exact rv_ss)
    |>.withField (fld := "lookahead") (by deflate_schema_field_tac) (by exact rv_lk)
    |>.withField (fld := "w_size") (by deflate_schema_field_tac) (by exact rv_ws)
    |>.withField (fld := "window") (by deflate_schema_field_tac) (by exact rv_win)
    |>.withField (fld := "match_start") (by deflate_schema_field_tac) (by exact rv_ms)
    |>.withField (fld := "block_start") (by deflate_schema_field_tac) (by exact rv_bs)
    |>.withField (fld := "insert") (by deflate_schema_field_tac) (by exact rv_ins)
    |>.withField (fld := "hash_size") (by deflate_schema_field_tac) (by exact rv_hs)
    |>.withField (fld := "prev") (by deflate_schema_field_tac) (by exact rv_pv)
    |>.withField (fld := "head") (by deflate_schema_field_tac) (by exact rv_hd))
  have hpow_lo : 2 ^ 9 ≤ 2 ^ wbits := Nat.pow_le_pow_right (by decide) h9
  have hpow_hi : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
  have hobl' := hobl m os dw strmPtr wsize' _ strstart lookahead insert matchStart blockStart wblk hpre hwin hs
    (by vc_field_vals_tac) (by vc_field_vals_tac) (by vc_field_vals_tac) (by vc_field_vals_tac)
    (by rw [hws_eq]; exact Nat.le_trans hpow_hi (by decide))
    ⟨hsize, by rw [hhs_eq]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h16) (by decide),
      by vc_field_vals_tac⟩ (by vc_field_vals_tac) (by vc_field_vals_tac) hwb ⟨r_ss, r_lk, r_ins, r_ms, r_bs⟩
  subst hws_eq
  refine ⟨_, strstart, lookahead, insert, BitVec.ofNat 32 matchStart, blockStart, wblk, hs,
    by rw [← hwinsz]; vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac,
    by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac,
    by simpa using hpow_lo, by simpa using hpow_hi, by omega, hins_le, by omega, by omega,
    hwb, hwperm, by omega, hne, hobl'.1, hobl'.2⟩

/-- `fillWindowSpec` modulo the entry/slide obligations `FwEntryLeaves`. -/
noncomputable def fillWindowSpecOfLeaves {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (hl : FwEntryLeaves h userExt inv meas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpecOfLoop h userExt inv meas (fwLoopVC_of_body (fwBodyVC_of_leaves h userExt inv meas hl))

/-- `fillWindowSpec` with the type of the `fill_window` field of `FrozenDeflateInternalSpecs`, modulo the
remaining per-branch obligations `hobl` (see `FwEntryObl`, `FwRestLeaves`, `FwInsLeaves`, `FwTailLeaves`). -/
noncomputable def fillWindowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (hobl : ∀ m os (dw : DeflateWitness) (strmPtr : Val) (wsize : Nat) (vals : FieldVals)
      (strstart look ins matchStart : Nat) (bks : Int) (wblk : Block),
      FillWindowPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0] →
      DeflateWindowInv' prog.tags gEnv m strmPtr dw →
      StructAt prog.tags m dw.stBid 0 internalStateSchema true vals →
      vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) →
      vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) →
      vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) →
      vals "w_size" = some (.int .u32 (BitVec.ofNat 32 wsize)) →
      wsize ≤ 32768 →
      (∃ hsize : Nat, hsize ≤ 65536 ∧ vals "hash_size" = some (.int .u32 (BitVec.ofNat 32 hsize))) →
      vals "prev" = some (.ptr dw.prevBid 0) →
      vals "head" = some (.ptr dw.headBid 0) →
      m.blocks dw.winBid = some wblk →
      (readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_start" = some matchStart ∧
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks) →
      FwEntryObl h userExt inv meas m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpecOfLeaves h userExt inv meas (fwEntryLeaves_of_obl h userExt inv meas hobl)

end Zlib.Proof
