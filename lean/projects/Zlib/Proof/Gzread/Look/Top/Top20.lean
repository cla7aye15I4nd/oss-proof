import Zlib.Proof.Gzread.Look.CopyOvf3
import Zlib.Proof.Gzread.Look.Top.Top19

/-! # `gz_look`: the whole `size ≠ 0` main path discharged; remaining: the `size == 0` init join
(`Zlib.Proof.GzreadLookTop20`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_availIn_le_size {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz a : Nat}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (ha : readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a) : a ≤ sz := by
  rcases h with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hszF] at f3; cases f3
  rw [hmd] at f1; cases f1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, availIn, _, hai, hnic⟩, _⟩ := hread ⟨hpos, rfl⟩
  rw [ha] at hai; cases hai
  rcases hnic with ⟨h0, _⟩ | ⟨o, _, hoa, _⟩
  · omega
  · omega

theorem gzr_lookMainObl10_proof {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {sz : Nat}
    (hc2 : ∀ c, contracts "gz_error" = some c → ∀ oo : OSState, (os.readBudget.isSome = true → oo.readBudget.isSome = true) →
      (∀ mm args, GzErrorCorePre prog gEnv m0 os0 mm oo args → c.pre mm oo args) ∧
      ∀ mm oo' args rv m' os', c.post mm oo' args rv m' os' → GzErrorCorePost prog gEnv m0 os0 mm oo' args rv m' os')
    (hk : ∀ rv m4 os4, GzrLookAt prog gEnv m0 os0 m os [.ptr gz 0] rv m4 os4 → k.onReturn rv m4 os4)
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gz 0])
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0) :
    GzrLookMainObl10 prog gEnv m0 os0 contracts k m os gz := by
  intro r m' os' hpo hr a ha _ gw' hst' hbidg c2 ob hc20 hout
  have hpo0 := hpo
  obtain ⟨gw, r1, gw'', hargs, _, hstA, ⟨_, _, _, _, _, hf1, hf2, _, _, _, _, hbud2, hstep⟩, _⟩ := hpo.2.2
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  subst hargs
  have hbid'' : gw''.gzBid = gw.gzBid := hstep.2.2.1
  have e'' : gw'' = gw' := GzStateInvBase.gzr_witness_unique hstep.2.2.2.2.1 hst'.2.1 (hbid''.trans hbidg.symm)
    hstep.2.2.2.2.2.1
  subst e''
  obtain ⟨gwL, hargsL, hstepL, hhowL, hhaveL⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
  have eL : gwL = gw := GzStateInvBase.gzr_witness_unique hstepL.2.1 hstA.2.1 hargsL.symm hstepL.2.2.1
  subst eL
  have hsz' : readNatField? prog.tags m' (.ptr gw''.gzBid 0) "gz_state" "size" = some sz := by
    have e := hf1 "size" (by simp); rw [hbid''] at e ⊢; exact readNatField?_of_field_eq e hsz
  have hhow' : readIntField? prog.tags m' (.ptr gw''.gzBid 0) "gz_state" "how" = some 0 := by
    have e := hf1 "how" (by simp); rw [hbid''] at e ⊢; exact readIntField?_of_field_eq e hhowL
  have hhave' : readNatField? prog.tags m' (.ptr gw''.gzBid 0) "gzFile_s" "have" = some 0 := by
    have e := hf2 "have" (by simp); rw [hbid''] at e ⊢; exact readNatField?_of_field_eq e hhaveL
  have ha' : readNatField? prog.tags m' (.ptr gw''.gzBid 136) "z_stream_s" "avail_in" = some a := by
    rw [hbid'']; exact ha
  exact gzr_lookCopyOvfObl (hc2 c2 hc20 os' hbud2)
    (fun rv m6 os6 L => hk _ _ _ (gzr_lookAt_avail_then hsz (Nat.pos_of_ne_zero hs0) hpo0 hr ha
      (by rw [hbid''] at L; exact L)))
    hst' hsz' (Nat.pos_of_ne_zero hs0) hout hhave' hhow'
    (gzr_availIn_le_size hst'.2.1 hst'.2.2.1 hsz' (Nat.pos_of_ne_zero hs0) ha')

/-- `gz_look` against the pre-tied post; the only remaining obligation is the `size == 0`
initialisation join `IS` (plus the `inflateInit2_` callee spec `I2`). -/
noncomputable def gzrLookSpecTop20 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzrLookInitObl10 prog gEnv m0 os0 m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0) :=
  gzrLookSpecTop19 h userExt hi I2 IS
    (fun m os gw hp sz hsz hs0 => gzr_lookMainObl10_proof
      (fun c hc oo _ => by
        cases hc
        refine ⟨fun mm args hh => ?_, fun mm oo' args rv m' os' hh => ?_⟩
        · change (gz_errorCoreSpec h userExt).spec.pre mm oo args; rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hh
        · change (gz_errorCoreSpec h userExt).spec.post mm oo' args rv m' os' at hh
          rw [(gz_errorCoreSpec h userExt).post_eq] at hh; exact hh)
      (fun _ _ _ hx => hx) hp hsz hs0)
    (fun m os gw hp hb sz hsz hs0 => gzr_lookMainObl10_proof
      (fun c hc oo hbb => by
        cases hc
        refine ⟨fun mm args hh => ⟨hbb hb, ?_⟩, fun mm oo' args rv m' os' hh => ?_⟩
        · change (gz_errorCoreSpec h userExt).spec.pre mm oo args; rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hh
        · change (gz_errorCoreSpec h userExt).spec.post mm oo' args rv m' os' at hh
          rw [(gz_errorCoreSpec h userExt).post_eq] at hh; exact hh)
      (fun _ _ _ hx => hx) hp hsz hs0)

/-- The frozen-typed corollary (weakening `GzrLookAt` to `FrozenGzLookPost`). -/
noncomputable def gzrLookSpecTop20F {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzrLookInitObl10 prog gEnv m0 os0 m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  gzrLookSpecFrozenOfAt (gzrLookSpecTop20 h userExt hi I2 IS)

end Zlib.Proof.Gzread
