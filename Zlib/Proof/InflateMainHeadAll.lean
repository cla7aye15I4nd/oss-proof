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

/-- Probe for G29: the shared `crc32` entry's parameter types vs the prototype's. -/
theorem hd_crc_ptys_probe :
    (crc32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys.map CTy.unqual =
      crc32ProtoParamTys.map CTy.unqual := by
  first | rfl | decide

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

end Zlib.Proof.InflateMain
