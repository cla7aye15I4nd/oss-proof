import Zlib.Proof.Gzread.Look.CopyVC
import Zlib.Proof.Gzread.Look.Top.Top18

/-! # `gz_look`: raw copy discharged (except the `gz_room` overflow branch); the main obligation narrows
to `GzrLookMainObl10` (`Zlib.Proof.GzreadLookTop19`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Remaining main obligation: the overflow branch of the raw copy, after a successful `gz_avail`. -/
def GzrLookMainObl10 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (k : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ r m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
    ∀ a, readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
    ∀ gw', GzReadStepPre prog gEnv m0 os0 m' os' gw' → gw'.gzBid = gz →
    ∀ c2 ob, contracts "gz_error" = some c2 → gw'.out? = some ob →
      GzrLookCopyOvfObl prog c2 (gzLoadKBlk k 1) m' os' gw' ob a

theorem gzr_lookMainObl9_of10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {sz : Nat}
    (hcm : ∀ c, contracts "memcpy" = some c → ∀ oo : OSState, (os.readBudget.isSome = true → oo.readBudget.isSome = true) →
      (∀ mm args, MemcpyPre mm oo args → c.pre mm oo args) ∧
      ∀ mm oo args rv m' os', c.post mm oo args rv m' os' → MemcpyPost mm oo args rv m' os')
    (hcr : ∀ c, contracts "gz_room" = some c → ∀ oo : OSState, (os.readBudget.isSome = true → oo.readBudget.isSome = true) →
      (∀ mm args, GzRoomPre prog gEnv m0 os0 mm oo args → c.pre mm oo args) ∧
      ∀ mm oo args rv m' os', c.post mm oo args rv m' os' → GzRoomPost prog mm oo args rv m' os')
    (hk : ∀ rv m4 os4, GzrLookAt prog gEnv m0 os0 m os [.ptr gz 0] rv m4 os4 → k.onReturn rv m4 os4)
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gz 0])
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0)
    (O : GzrLookMainObl10 prog gEnv m0 os0 contracts k m os gz) :
    GzrLookMainObl9 prog gEnv m0 os0 contracts k m os gz := by
  intro r m' os' hpo hr a ha ha0 ib io blk bs hni _ _ _
  have hpo0 := hpo
  obtain ⟨gw, r1, gw', hargs, _, hstA, ⟨_, _, _, _, _, hf1, hf2, _, _, _, _, hbud2, hstep⟩, _⟩ := hpo.2.2
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  subst hargs
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.1
  obtain ⟨gwL, hargsL, hstepL, hhowL, hhaveL⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
  have eL : gwL = gw := GzStateInvBase.gzr_witness_unique hstepL.2.1 hstA.2.1 hargsL.symm
    hstepL.2.2.1
  subst eL
  have hst' := gzr_stepPre_of_post hstep
  have hsz' : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz := by
    have e := hf1 "size" (by simp); rw [hbid'] at e ⊢; exact readNatField?_of_field_eq e hsz
  have hhow' : readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "how" = some 0 := by
    have e := hf1 "how" (by simp); rw [hbid'] at e ⊢; exact readIntField?_of_field_eq e hhowL
  have hhave' : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" = some 0 := by
    have e := hf2 "have" (by simp); rw [hbid'] at e ⊢; exact readNatField?_of_field_eq e hhaveL
  have h136 : (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) = (136 : Int64) := by decide
  rw [h136] at hni
  rw [← hbid'] at ha hni ⊢
  exact gzr_lookCopyObl (fun c hc => hcm c hc os' hbud2) (fun c hc => hcr c hc os' hbud2)
    (fun rv m6 os6 L => hk _ _ _ (gzr_lookAt_avail_then hsz (Nat.pos_of_ne_zero hs0) hpo0 hr
      (by rw [← hbid']; exact ha) (by rw [hbid'] at L; exact L)))
    hst' hsz' (Nat.pos_of_ne_zero hs0) hhave' hhow' ha ha0 hni
    (fun c2 ob hc2 hout => O r m' os' hpo0 hr a (by rw [← hbid']; exact ha) ha0 gw' hst' hbid' c2 ob hc2 hout)

/-- `gz_look` against the pre-tied post; remaining: the size-0 init join and the `gz_room` overflow branch of the raw copy. -/
noncomputable def gzrLookSpecTop19 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzrLookInitObl10 prog gEnv m0 os0 m os gw.gzBid)
    (OS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzrLookMainObl10 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzrLookMainObl10 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0) :=
  gzrLookSpecTop18 h userExt hi I2 IS
    (fun m os gw hp sz hsz hs0 => gzr_lookMainObl9_of10
      (fun c hc oo _ => by
        cases hc
        exact ⟨fun _ _ hh => hh, fun _ _ _ _ _ _ hh => hh⟩)
      (fun c hc oo _ => by
        cases hc
        refine ⟨fun mm args hh => ?_, fun mm oo' args rv m' os' hh => ?_⟩
        · change (gzRoomSpec h userExt).spec.pre mm oo args; rw [(gzRoomSpec h userExt).pre_eq]; exact hh
        · change (gzRoomSpec h userExt).spec.post mm oo' args rv m' os' at hh
          rw [(gzRoomSpec h userExt).post_eq] at hh; exact hh)
      (fun _ _ _ hx => hx) hp hsz hs0 (OS m os gw hp sz hsz hs0))
    (fun m os gw hp hb sz hsz hs0 => gzr_lookMainObl9_of10
      (fun c hc oo hbb => by
        cases hc
        exact ⟨fun _ _ hh => ⟨hbb hb, hh⟩, fun _ _ _ _ _ _ hh => hh⟩)
      (fun c hc oo hbb => by
        cases hc
        refine ⟨fun mm args hh => ⟨hbb hb, ?_⟩, fun mm oo' args rv m' os' hh => ?_⟩
        · change (gzRoomSpec h userExt).spec.pre mm oo args; rw [(gzRoomSpec h userExt).pre_eq]; exact hh
        · change (gzRoomSpec h userExt).spec.post mm oo' args rv m' os' at hh
          rw [(gzRoomSpec h userExt).post_eq] at hh; exact hh)
      (fun _ _ _ hx => hx) hp hsz hs0 (OT m os gw hp hb sz hsz hs0))

end Zlib.Proof.Gzread
