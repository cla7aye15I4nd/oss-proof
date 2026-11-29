import Zlib.Proof.InflateMainArms
import Zlib.Proof.InflateMainHeadNameStore
import Zlib.Proof.InflateMainHeadExlenNull
import Zlib.Proof.InflateMainHeadGzipArm
import Zlib.Proof.InflateMainHeadFlags
import Zlib.Proof.InflateMainHeadTime
import Zlib.Proof.InflateMainHeadOs
import Zlib.Proof.InflateMainHeadHcrc
import Zlib.Proof.InflateMainHeadDictRet
import Zlib.Proof.InflateMainHeadLength
import Zlib.Proof.InflateMainHeadCheckMid

/-!
# `Zlib.Proof.InflateMainHeadAll` — the header / trailer cases as switch arms (`IfArmOK`)

Uniform hypotheses: `hbud` (strict-mode read budget) and `hTI : HdTotalsInv ctx` (G28); the
contract environment is `ctx.contracts strict` (`hd_hdrContracts`, `hd_memcpyC`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (contractsFor contractsFor_lookup erase_annotateInfbackList annotateInfbackListAux)

set_option maxRecDepth 200000

variable {ctx : IfCtx} {strict : Bool}

/-- `IfHdrContracts` for the shared contract environment. -/
noncomputable def hd_hdrContracts (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hcrc : HdCallC (ctx.contracts strict) strict "crc32"
      (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract) :
    IfHdrContracts ctx (ctx.contracts strict) where
  st := strict
  bud := hbud
  adler := by
    obtain ⟨c, h1, h2, h3, h4, h5, h6, h7⟩ := contractsFor_lookup (strict := strict) ctx.specs_adler32
    exact ⟨c, h1, h2, h3, h4, h5, h6, h7⟩
  crc := hcrc

/-- `IfMemcpyContract` for the shared contract environment. -/
theorem hd_memcpyC : IfMemcpyContract ctx strict (ctx.contracts strict) := by
  have hsp : ctx.specs "memcpy" = some (ifMemcpySpec ctx) := by
    rw [ctx.specs_libc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      zlibLibcSafeSpecEnv_ne_LSEEK _ _ (by decide)]
    rfl
  exact contractsFor_lookup (strict := strict) hsp

/-- The loop rule's step continuation gives the case rule (at the entry measure). -/
theorem hd_caseK {n : Nat} {kp : ContPost} {s : SymState} (hTI : HdTotalsInv ctx)
    (hK : IfStepK ctx strict n kp) (hn : strict = true → n = ifMeas ctx s) :
    IfCaseK ctx (ifMeas ctx s) kp :=
  ⟨fun s' hlt hinv => by
    obtain ⟨rv', sf', sv', hh', _⟩ := hinv
    exact hK.1 s' rv' sf' sv' hh' (fun hs => by rw [hn hs]; exact hlt), hK.2, hTI⟩

theorem hd_drop_split {L : List CStmt} {i j : Nat} {v : Int} {tl : List CStmt}
    (h : (L.drop i).take j = .caseStmt v .nop :: tl) :
    L.drop (i + 1) = tl ++ L.drop (i + j) := by
  have h1 := List.take_append_drop j (L.drop i)
  rw [h, List.drop_drop] at h1
  have h2 : L.drop (i + 1) = (L.drop i).drop 1 := by rw [List.drop_drop]
  rw [h2, ← h1]
  rfl

def hdR58 : List AnnStmt := (annotateInfbackListAux ifAnnCfg0 0 0 (ifSwitchList.drop 58)).1

theorem hd_hdR58_nolabel (lbl : String) : AnnStmt.annHasLabelList lbl hdR58 = false := by
  unfold hdR58; rfl

def hdAnnHcrc (ctx : IfCtx) (strict : Bool) : List AnnStmt := hcrcTail ctx strict ++ hdR58

theorem hd_erase_hcrc : AnnStmt.eraseList (hdAnnHcrc ctx strict) = ifSwitchList.drop 53 := by
  unfold hdAnnHcrc
  rw [ifa_eraseList_append, hd_drop_split (ifSwitchList_hcrc ctx strict), hdR58, erase_annotateInfbackList]

theorem hda_hcrc (hTI : HdTotalsInv ctx) (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hcrc : HdCallC (ctx.contracts strict) strict "crc32"
      (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract) :
    IfArmOK ctx strict (ifSwitchList.drop 53) 16188 := by
  intro n kp rv sf sv s hK _ hh hm hn
  refine ⟨hdAnnHcrc ctx strict, hd_erase_hcrc, ?_⟩
  exact vc_hcrc_case hTI (hd_hdrContracts hbud hcrc) hd_hdR58_nolabel
    (HdrState.of_loop hh rfl (by omega) (by omega)) hm (hd_caseK hTI hK hn)

abbrev HdCrcC (ctx : IfCtx) (strict : Bool) : Prop :=
  HdCallC (ctx.contracts strict) strict "crc32" (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toCallContract

theorem hd_drop_cons {L : List CStmt} {i j : Nat} {c : CStmt} {tl : List CStmt}
    (h : (L.drop i).take j = c :: tl) : L.drop i = c :: L.drop (i + 1) := by
  have e : L.drop (i + 1) = (L.drop i).drop 1 := by rw [List.drop_drop]
  rcases hL : L.drop i with _ | ⟨a, r⟩
  · rw [hL] at h; simp at h
  rw [hL] at h e
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by cases j <;> simp_all⟩
  simp only [List.take_succ_cons, List.cons.injEq] at h
  rw [h.1, e]; rfl

theorem hd_add_case {strict : Bool} {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {s : SymState} {v : Int} {hd : AnnStmt}
    {tl : List AnnStmt}
    (h : vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: tl)) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (.caseStmt v .nop :: hd :: tl) := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk]
  exact h

abbrev hdI (ctx : IfCtx) (strict : Bool) := hdStrInv ctx strict

def hdAnnComment (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  commentTail (hdI ctx strict) hdStrMeas ++ (.caseStmt 16188 .nop :: hdAnnHcrc ctx strict)
def hdAnnName (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  nameTail (hdI ctx strict) hdStrMeas ++ (.caseStmt 16187 .nop :: hdAnnComment ctx strict)
def hdAnnExtra (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  extraTail ++ (.caseStmt 16186 .nop :: hdAnnName ctx strict)
def hdAnnExlen (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  exlenTail ctx strict ++ (.caseStmt 16185 .nop :: hdAnnExtra ctx strict)
def hdAnnOs (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  osTail ctx strict ++ (.caseStmt 16184 .nop :: hdAnnExlen ctx strict)
def hdAnnTime (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  timeTail ctx strict ++ (.caseStmt 16183 .nop :: hdAnnOs ctx strict)
def hdAnnFlags (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  flagsTail ctx strict ++ (.caseStmt 16182 .nop :: hdAnnTime ctx strict)

theorem hd_erase_comment : AnnStmt.eraseList (hdAnnComment ctx strict) = ifSwitchList.drop 50 := by
  unfold hdAnnComment
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, hd_erase_hcrc,
    hd_drop_split (ifSwitchList_comment (hdI ctx strict) hdStrMeas), hd_drop_cons (ifSwitchList_hcrc ctx strict)]
  rfl
theorem hd_erase_name : AnnStmt.eraseList (hdAnnName ctx strict) = ifSwitchList.drop 46 := by
  unfold hdAnnName
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, hd_erase_comment,
    hd_drop_split (ifSwitchList_name (hdI ctx strict) hdStrMeas),
    hd_drop_cons (ifSwitchList_comment (hdI ctx strict) hdStrMeas)]
  rfl
theorem hd_erase_extra : AnnStmt.eraseList (hdAnnExtra ctx strict) = ifSwitchList.drop 42 := by
  unfold hdAnnExtra
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, hd_erase_name, hd_drop_split ifSwitchList_extra,
    hd_drop_cons (ifSwitchList_name (hdI ctx strict) hdStrMeas)]
  rfl
theorem hd_erase_exlen : AnnStmt.eraseList (hdAnnExlen ctx strict) = ifSwitchList.drop 39 := by
  unfold hdAnnExlen
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, hd_erase_extra,
    hd_drop_split (ifSwitchList_exlen ctx strict), hd_drop_cons ifSwitchList_extra]
  rfl
theorem hd_erase_os : AnnStmt.eraseList (hdAnnOs ctx strict) = ifSwitchList.drop 33 := by
  unfold hdAnnOs
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, hd_erase_exlen,
    hd_drop_split (ifSwitchList_os ctx strict), hd_drop_cons (ifSwitchList_exlen ctx strict)]
  rfl
theorem hd_erase_time : AnnStmt.eraseList (hdAnnTime ctx strict) = ifSwitchList.drop 27 := by
  unfold hdAnnTime
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, hd_erase_os,
    hd_drop_split (ifSwitchList_time ctx strict), hd_drop_cons (ifSwitchList_os ctx strict)]
  rfl
theorem hd_erase_flags : AnnStmt.eraseList (hdAnnFlags ctx strict) = ifSwitchList.drop 18 := by
  unfold hdAnnFlags
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, hd_erase_time,
    hd_drop_split (ifSwitchList_flags ctx strict), hd_drop_cons (ifSwitchList_time ctx strict)]
  rfl

/-- The chain from a header mode to the HCRC break, given the facts at its entry. -/
abbrev HdChain (ctx : IfCtx) (strict : Bool) (ann : List AnnStmt) (v : Nat) : Prop :=
  ∀ (n : Nat) (kp : ContPost) rv sf sv s, IfCaseK ctx n kp → HdrState ctx n rv sf sv s →
    sf.mode.toNat = v →
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s ann

variable (hTI : HdTotalsInv ctx) (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
  (hcrc : HdCrcC ctx strict)

include hTI hbud hcrc in
theorem hd_chain_comment : HdChain ctx strict (hdAnnComment ctx strict) 16187 := by
  intro n kp rv sf sv s hK h hm
  exact vc_comment_case_full (hd_hdrContracts hbud hcrc) (fun lbl => by rfl) h hm hK
    (fun rv' sf' sv' s' h' hm' => hd_add_case
      (vc_hcrc_case hTI (hd_hdrContracts hbud hcrc) hd_hdR58_nolabel h' hm' hK))

include hTI hbud hcrc in
theorem hd_chain_name : HdChain ctx strict (hdAnnName ctx strict) 16186 := by
  intro n kp rv sf sv s hK h hm
  exact vc_name_case_full (hd_hdrContracts hbud hcrc) (fun lbl => by rfl) h hm hK
    (fun rv' sf' sv' s' h' hm' _ => hd_add_case (hd_chain_comment hTI hbud hcrc n kp _ _ _ s' hK h' hm'))

include hTI hbud hcrc in
theorem hd_chain_extra : ∀ (n : Nat) (kp : ContPost) rv sf sv s, IfCaseK ctx n kp →
    HdrState ctx n rv sf sv s → sf.mode.toNat = 16185 →
    (hdrFlagX sf → ctx.head0 ≠ .null → ∃ elen,
      readNatField? ctx.prog.tags s.mem ctx.head0 "gz_header_s" "extra_len" = some elen ∧
        sf.length.toNat ≤ elen) →
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s
      (hdAnnExtra ctx strict) := by
  intro n kp rv sf sv s hK h hm hlen
  exact vc_extra_case_full (hd_hdrContracts hbud hcrc) hd_memcpyC hbud (fun lbl => by rfl) h hm hK hlen
    (fun rv' sf' s' h' hm' _ => hd_add_case (hd_chain_name hTI hbud hcrc n kp _ _ _ s' hK h' hm'))

include hTI hbud hcrc in
theorem hd_chain_exlen : HdChain ctx strict (hdAnnExlen ctx strict) 16184 := by
  intro n kp rv sf sv s hK h hm
  exact vc_exlen_case_full (hd_hdrContracts hbud hcrc) (fun lbl => by rfl) h hm hK
    (fun rv' sf' s' h' hm' hel => hd_add_case (hd_chain_extra hTI hbud hcrc n kp _ _ _ s' hK h' hm'
      (fun hx hnn => ⟨_, hel hx hnn, Nat.le_refl _⟩)))

include hTI hbud hcrc in
theorem hd_chain_os : HdChain ctx strict (hdAnnOs ctx strict) 16183 := by
  intro n kp rv sf sv s hK h hm
  exact vc_os_case (hd_hdrContracts hbud hcrc) (fun lbl => by rfl) h hm hK
    (fun rv' sf' s' h' hm' _ => hd_add_case (hd_chain_exlen hTI hbud hcrc n kp _ _ _ s' hK h' hm'))

include hTI hbud hcrc in
theorem hd_chain_time : HdChain ctx strict (hdAnnTime ctx strict) 16182 := by
  intro n kp rv sf sv s hK h hm
  exact vc_time_case (hd_hdrContracts hbud hcrc) (fun lbl => by rfl) h hm hK
    (fun rv' sf' s' h' hm' _ => hd_add_case (hd_chain_os hTI hbud hcrc n kp _ _ _ s' hK h' hm'))

include hTI hbud hcrc in
theorem hd_chain_flags : HdChain ctx strict (hdAnnFlags ctx strict) 16181 := by
  intro n kp rv sf sv s hK h hm
  exact vc_flags_case hTI (hd_hdrContracts hbud hcrc) (fun lbl => by rfl) h hm hK
    (fun rv' sf' s' h' hm' _ => hd_add_case (hd_chain_time hTI hbud hcrc n kp _ _ _ s' hK h' hm'))

include hTI in
/-- An arm from a chain lemma. -/
theorem hda_of_chain {ann : List AnnStmt} {i v : Nat} (he : AnnStmt.eraseList ann = ifSwitchList.drop i)
    (hlo : 16181 ≤ v) (hhi : v ≤ 16190) (hc : HdChain ctx strict ann v) :
    IfArmOK ctx strict (ifSwitchList.drop i) v := by
  intro n kp rv sf sv s hK _ hh hm hn
  exact ⟨ann, he, hc _ kp rv sf sv s (hd_caseK hTI hK hn)
    (HdrState.of_loop hh rfl (by omega) (by omega)) hm⟩

include hTI hbud hcrc in
theorem hda_flags : IfArmOK ctx strict (ifSwitchList.drop 18) 16181 :=
  hda_of_chain hTI hd_erase_flags (by decide) (by decide) (hd_chain_flags hTI hbud hcrc)
include hTI hbud hcrc in
theorem hda_time : IfArmOK ctx strict (ifSwitchList.drop 27) 16182 :=
  hda_of_chain hTI hd_erase_time (by decide) (by decide) (hd_chain_time hTI hbud hcrc)
include hTI hbud hcrc in
theorem hda_os : IfArmOK ctx strict (ifSwitchList.drop 33) 16183 :=
  hda_of_chain hTI hd_erase_os (by decide) (by decide) (hd_chain_os hTI hbud hcrc)
include hTI hbud hcrc in
theorem hda_exlen : IfArmOK ctx strict (ifSwitchList.drop 39) 16184 :=
  hda_of_chain hTI hd_erase_exlen (by decide) (by decide) (hd_chain_exlen hTI hbud hcrc)
include hTI hbud hcrc in
theorem hda_name : IfArmOK ctx strict (ifSwitchList.drop 46) 16186 :=
  hda_of_chain hTI hd_erase_name (by decide) (by decide) (hd_chain_name hTI hbud hcrc)
include hTI hbud hcrc in
theorem hda_comment : IfArmOK ctx strict (ifSwitchList.drop 50) 16187 :=
  hda_of_chain hTI hd_erase_comment (by decide) (by decide) (hd_chain_comment hTI hbud hcrc)

/-! ## HEAD, LENGTH, EXTRA (from a loop head), DICTID / DICT -/

def hdR17 : List AnnStmt := (annotateInfbackListAux ifAnnCfg0 0 0 (ifSwitchList.drop 17)).1

theorem hd_erase_head : AnnStmt.eraseList (ifHeadTail ctx strict ++ hdR17) = ifSwitchList.drop 1 := by
  have h := hd_drop_split (L := ifSwitchList) (i := 0) (j := 17)
    (by rw [List.drop_zero]; exact ifSwitchList_head ctx strict)
  rw [ifa_eraseList_append, hdR17, erase_annotateInfbackList]
  simpa using h.symm

include hTI hbud hcrc in
theorem hda_head : IfArmOK ctx strict (ifSwitchList.drop 1) 16180 := by
  intro n kp rv sf sv s hK _ hh hm hn
  refine ⟨ifHeadTail ctx strict ++ hdR17, hd_erase_head, ?_⟩
  obtain ⟨rv', sf', sv', he, hn'⟩ := HeadEntry.of_loopInvL (n := ifMeas ctx s) ⟨rv, sf, sv, hh, rfl⟩
    (fun sf2 ⟨rv2, sv2, hc2⟩ => (Option.some.inj (hc2.state_at.readNat_mode_b.symm.trans
      hh.core.state_at.readNat_mode_b)).trans hm)
  exact vc_head_case_all hTI (hd_hdrContracts hbud hcrc) (fun lbl => by unfold hdR17; rfl) he hn'
    (hd_caseK hTI hK hn)

def hdAnnLength (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  lengthTail ctx strict ++ (.caseStmt 16208 .nop :: ifSwAnn 182)

theorem hd_erase_length : AnnStmt.eraseList (hdAnnLength ctx strict) = ifSwitchList.drop 179 := by
  unfold hdAnnLength ifSwAnn
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, erase_annotateInfbackList,
    hd_drop_split (ifSwitchList_lengthCase ctx strict)]
  rfl

/-- Monotonicity of the loop rule's step continuation. -/
theorem hd_stepK_mono {n n' : Nat} {kp : ContPost} (hK : IfStepK ctx strict n kp) (hle : strict = true → n' ≤ n) :
    IfStepK ctx strict n' kp :=
  ⟨fun s rv sf sv hh hlt => hK.1 s rv sf sv hh (fun hs => Nat.lt_of_lt_of_le (hlt hs) (hle hs)), hK.2⟩

include hTI in
theorem hd_chain_length {n : Nat} {kp : ContPost} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hK : IfStepK ctx strict n kp) (hh : IfHead ctx rv sf sv s) (hm : sf.mode.toNat = 16207)
    (hn : strict = true → n = ifMeas ctx s) :
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s
      (hdAnnLength ctx strict) := by
  obtain ⟨a, tl, e⟩ : ∃ a tl, ifSwAnn 182 = a :: tl := ⟨_, _, rfl⟩
  unfold hdAnnLength
  rw [e]
  refine vc_length_case (fun lbl => by rw [← e]; unfold ifSwAnn; rfl) hTI hh rfl hm (hd_caseK hTI hK hn)
    (fun s' _ hinv hmd => ?_)
  obtain ⟨rv', sf', sv', hh', _⟩ := hinv
  refine hd_add_case ?_
  rw [← e]
  exact ifa_case_doneG hh' (hmd _ _ _ hh'.core) hK.2

include hTI in
theorem hda_length : IfArmOK ctx strict (ifSwitchList.drop 179) 16207 := by
  intro n kp rv sf sv s hK _ hh hm hn
  exact ⟨hdAnnLength ctx strict, hd_erase_length, hd_chain_length hTI hK hh hm hn⟩

def hdAnnCheck (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  hdCheckTail ctx strict ++ (.caseStmt 16207 .nop :: hdAnnLength ctx strict)

theorem hd_erase_check : AnnStmt.eraseList (hdAnnCheck ctx strict) = ifSwitchList.drop 176 := by
  unfold hdAnnCheck
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, hd_erase_length, hd_drop_split (hd_ifSwitchList_check ctx strict),
    hd_drop_cons (ifSwitchList_lengthCase ctx strict)]
  rfl

include hTI in
theorem hda_check (hupd : HdChkUpdVC ctx strict (ctx.contracts strict)) : IfArmOK ctx strict (ifSwitchList.drop 176) 16206 := by
  intro n kp rv sf sv s hK _ hh hm hn
  refine ⟨hdAnnCheck ctx strict, hd_erase_check, ?_⟩
  unfold hdAnnCheck
  exact hd_vc_check_case (fun lbl => by rfl) hTI hh rfl hm (hd_caseK hTI hK hn)
    (hd_check_wrap hh rfl hm (hd_caseK hTI hK hn) (hd_chkMid_holds hTI hupd))
    (fun rv' sf' sv' s' hh' hm' hle => by
      unfold hdAnnLength
      obtain ⟨a, tl, e⟩ : ∃ a tl, lengthTail ctx strict ++ (.caseStmt 16208 .nop :: ifSwAnn 182) = a :: tl :=
        ⟨_, _, rfl⟩
      rw [e]
      refine hd_add_case ?_
      rw [← e]
      exact hd_chain_length hTI (hd_stepK_mono (n' := ifMeas ctx s') hK (fun hs => by rw [hn hs]; exact hle))
        hh' hm' (fun _ => rfl))

theorem hd_hdrFlagX_iff {sf : IfFields} (hx : hdrFlagX sf) : (sf.flags &&& 0x400#32) ≠ 0#32 := by
  have e1 : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofNat IntKind.i32.bits sf.flags.toNat)) =
      sf.flags := by
    show BitVec.ofInt 32 (BitVec.ofNat 32 sf.flags.toNat).toInt = sf.flags
    rw [BitVec.ofInt_toInt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e2 : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 1024)) = 0x400#32 := by
    rfl
  unfold hdrFlagX at hx
  rw [e1, e2] at hx
  exact hx

/-- The EXTRA entry fact from the shared invariant at a loop head (the public contract's
EXTRA-state clause in `IfHead.headC`). -/
theorem hd_extra_hlen {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hm : sf.mode.toNat = 16185) :
    hdrFlagX sf → ctx.head0 ≠ .null → ∃ elen,
      readNatField? ctx.prog.tags s.mem ctx.head0 "gz_header_s" "extra_len" = some elen ∧
        sf.length.toNat ≤ elen := by
  intro hx hnn
  rcases hh.headC with h0 | ⟨hr, _, _, _, hX⟩
  · exact absurd h0 hnn
  obtain ⟨elen, hel⟩ := hr.2.2.1
  have hmd : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16185 := by
    rw [hh.core.state_at.readNat_mode_b, hm]
  have hfl : readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "flags" =
      some (.int .i32 sf.flags) :=
    (readField?_state_eq (ctx := ctx) (fd := ⟨"flags", 28, .int .i32, 4, 4⟩)).trans hh.core.state_at.rd_flags
  have hln : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "length" =
      some sf.length.toNat := by
    unfold readNatField?
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
      (readField?_state_eq (ctx := ctx) (fd := ⟨"length", 108, .int .u32, 4, 4⟩)).trans
        hh.core.state_at.rd_length]
    rfl
  exact ⟨elen, hel, (hX sf.flags _ _ hmd hfl (hd_hdrFlagX_iff hx) hln hel).1⟩

include hTI hbud hcrc in
theorem hda_extra : IfArmOK ctx strict (ifSwitchList.drop 42) 16185 := by
  intro n kp rv sf sv s hK _ hh hm hn
  exact ⟨_, hd_erase_extra, hd_chain_extra hTI hbud hcrc _ kp rv sf sv s (hd_caseK hTI hK hn)
    (HdrState.of_loop hh rfl (by omega) (by omega)) hm (hd_extra_hlen hh hm)⟩

/-- G30: the `Z_NEED_DICT` return post (`IfCallPostG ctx 2`) from the facts at that return. -/
abbrev HdDictPost (ctx : IfCtx) : Prop :=
  ∀ rv sf sv s', HdDictRetPre ctx rv sf sv s' →
    IfCallPostG ctx (.int .i32 (BitVec.ofInt IntKind.i32.bits 2)) s'.exitFn s'.os

def hdAnnDict (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  dictTail ++ (.caseStmt 16191 .nop :: ifTypeAnn ctx strict)

def hdAnnDictid (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  dictidTail ctx strict ++ (.caseStmt 16190 .nop :: hdAnnDict ctx strict)

theorem hd_erase_dict : AnnStmt.eraseList (hdAnnDict ctx strict) = ifSwitchList.drop 64 := by
  unfold hdAnnDict
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, erase_ifTypeAnn, hd_drop_split ifSwitchList_dict]
  rfl

theorem hd_erase_dictid : AnnStmt.eraseList (hdAnnDictid ctx strict) = ifSwitchList.drop 59 := by
  unfold hdAnnDictid
  rw [ifa_eraseList_append, AnnStmt.eraseList_cons, hd_erase_dict,
    hd_drop_split (ifSwitchList_dictid ctx strict), hd_drop_cons ifSwitchList_dict]
  rfl

/-- G31: the entry stream pointers are pointer values (from the pointer-typed fields). -/
abbrev HdPtrs0 (ctx : IfCtx) : Prop :=
  (ctx.nextIn0 = .null ∨ ∃ b o, ctx.nextIn0 = .ptr b o) ∧ (ctx.nextOut0 = .null ∨ ∃ b o, ctx.nextOut0 = .ptr b o)

include hTI hbud hcrc in
theorem hd_chain_dict (hpost : HdDictPost ctx) (hptr : HdPtrs0 ctx) : ∀ (n : Nat) (kp : ContPost) rv sf sv s,
    IfStepK ctx strict n kp → IfRetKG ctx kp → (strict = true → ifMeas ctx s ≤ n) →
    HdrState ctx (ifMeas ctx s) rv sf sv s → sf.mode.toNat = 16190 →
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s
      (hdAnnDict ctx strict) := by
  intro n kp rv sf sv s hK hR hle h hm
  have hKc : IfCaseK ctx (ifMeas ctx s) kp :=
    ⟨fun s' hlt hinv => by
      obtain ⟨rv', sf', sv', hh', _⟩ := hinv
      exact hK.1 s' rv' sf' sv' hh' (fun hs => Nat.lt_of_lt_of_le hlt (hle hs)), hK.2, hTI⟩
  have hc := h.core
  have hput : rv.put = .null ∨ ∃ b o, rv.put = .ptr b o := by
    rcases hc.out_buf.2.1 with ⟨_, hp⟩ | ⟨ob, oo, _, hp⟩
    · rw [hp]; exact hptr.2
    · exact Or.inr ⟨_, _, hp⟩
  have hnxt : rv.next = .null ∨ ∃ b o, rv.next = .ptr b o := by
    rcases hc.in_buf.2.2 with ⟨_, hp⟩ | ⟨ib, io, _, _, _, hp⟩
    · rw [hp]; exact hptr.1
    · exact Or.inr ⟨_, _, hp⟩
  unfold hdAnnDict
  obtain ⟨a, tl, e⟩ : ∃ a tl, ifTypeAnn ctx strict = a :: tl := ⟨_, _, rfl⟩
  rw [e]
  refine vc_dict_case_ret (hd_hdrContracts hbud hcrc) (fun lbl => by rw [← e]; rfl) hTI h hm hR hput hnxt
    (fun s2 hc2 _ => (hTI _ _ _ _ hc2).1) (fun s' hp => hpost rv sf sv s' hp) (fun s' hlt hinv hmd => ?_)
  obtain ⟨rv', sf', sv', hh', _⟩ := hinv
  refine hd_add_case ?_
  rw [← e]
  exact if_step_type_ctx hbud (hd_stepK_mono (n' := ifMeas ctx s') hK
    (fun hs => Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (hle hs)))) hh' (fun _ => rfl) (Or.inl (hmd _ _ _ hh'.core))

include hTI hbud hcrc in
theorem hda_dict (hpost : HdDictPost ctx) :
    IfArmOK ctx strict (ifSwitchList.drop 64) 16190 := by
  intro n kp rv sf sv s hK hR hh hm hn
  exact ⟨_, hd_erase_dict, hd_chain_dict hTI hbud hcrc hpost ctx.ptrShapes n kp rv sf sv s hK hR
    (fun hs => Nat.le_of_eq (hn hs).symm) (HdrState.of_loop hh rfl (by omega) (by omega)) hm⟩

include hTI hbud hcrc in
theorem hda_dictid (hpost : HdDictPost ctx) :
    IfArmOK ctx strict (ifSwitchList.drop 59) 16189 := by
  intro n kp rv sf sv s hK hR hh hm hn
  refine ⟨hdAnnDictid ctx strict, hd_erase_dictid, ?_⟩
  unfold hdAnnDictid
  exact vc_dictid_case (fun lbl => by rfl) (HdrState.of_loop hh rfl (by omega) (by omega)) hm
    (hd_caseK hTI hK hn) (fun rv' sf' s' h' hm' => by
      unfold hdAnnDict
      obtain ⟨a, tl, e⟩ : ∃ a tl, dictTail ++ (.caseStmt 16191 .nop :: ifTypeAnn ctx strict) = a :: tl :=
        ⟨_, _, rfl⟩
      rw [e]
      refine hd_add_case ?_
      rw [← e]
      have hm0 : ifMeas ctx s' ≤ ifMeas ctx s := h'.meas
      exact (show vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
        kp s' (hdAnnDict ctx strict) from
        hd_chain_dict hTI hbud hcrc hpost ctx.ptrShapes n kp rv' sf' _ s' hK hR
          (fun hs => by rw [hn hs]; exact hm0) (h'.hd_mono (Nat.le_refl _)) hm'))

end Zlib.Proof.InflateMain
