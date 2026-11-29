import Zlib.Proof.GzreadLookTop9
import Zlib.Proof.GzreadLookVC26

/-! # `gz_look`: the `direct == -1 || junk == 0` tail (`inflateReset; how = GZIP; junk = (junk != -1);
direct = 0; return 0`) reduced to the `inflateReset` call obligation (`Zlib.Proof.GzreadLookTop10`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `inflateReset(strm)` pre/post, then the three stores and `return 0` (returns go to `R`). -/
def GzLookDJTailObl (prog : Prog) (contracts : ContractEnv) (R : Val → Mem → OSState → Prop) (m : Mem) (os : OSState)
    (gz : BlockId) : Prop :=
  ∀ c, contracts "inflateReset" = some c →
    c.pre m os [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))] ∧
    ∀ rv m1 os1, c.post m os [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))] rv m1 os1 →
      ∃ (vals1 : FieldVals) (jv : BitVec 32), StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
        vals1 "junk" = some (.int .i32 jv) ∧
        ∀ m4 vals4, StructAt prog.tags m4 gz 0 gzStateSchema true vals4 →
          vals4 = ((vals1.set "how" (.int .i32 (BitVec.ofInt 32 2))).set "junk"
            (.int .i32 (if decide (jv.toInt ≠ (BitVec.ofInt 32 (-1)).toInt) then 1 else 0))).set
            "direct" (.int .i32 (BitVec.ofInt 32 0)) →
          MemMutRange m1 m4 gz 64 76 →
          R (.int .i32 (BitVec.ofInt 32 0)) m4 os1

theorem gzLook_djTail_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (S : GzLookMainSigs contracts) (O : GzLookDJTailObl prog contracts K.onReturn m os gz) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzLookRegs gz, stack := [], mem := m, os := os } (gzLookDJList.drop 1) := by
  obtain ⟨⟨c, hc⟩, _, _, _, SR, _⟩ := S
  obtain ⟨hsym, hret, hpt, hva⟩ := SR c hc
  obtain ⟨hpre, HP⟩ := O c hc
  exact gzLook_djTail h hc hsym hret hpt hva hpre HP

/-- Remaining `size ≠ 0` obligations, per program point. -/
def GzLookMainObl3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (k : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  (∀ r m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∀ a, readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      GzLookHNObl prog contracts (gzLoadKBlk k 1) m' os' gz) ∧
  (∀ r m' os' a', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' →
      r.toInt ≠ -1 → readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a' → a' ≠ 0 →
      GzLookDJTailObl prog contracts k.onReturn m' os' gz) ∧
  (∀ j a, readIntField? prog.tags m (.ptr gz 0) "gz_state" "junk" = some j →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a → (j ≠ 0 ∨ a ≠ 0) →
      GzLookDJTailObl prog contracts k.onReturn m os gz)

theorem gzLookMainObl2_of3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (S : GzLookMainSigs contracts) (O : GzLookMainObl3 prog gEnv m0 os0 contracts k m os gz) :
    GzLookMainObl2 prog gEnv m0 os0 strict contracts k m os gz :=
  ⟨O.1, fun _ r m' os' a' hpo hr ha ha0 => gzLook_djTail_of h S (O.2.1 r m' os' a' hpo hr ha ha0),
    fun _ j a hj ha hja => gzLook_djTail_of h S (O.2.2 j a hj ha hja)⟩

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzLookInitObl8` and
`GzLookMainObl3`. -/
noncomputable def gzLookSpecTop10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl8 prog gEnv m0 os0 (gz_errorCoreSpec h userExt).spec.toSafeSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl8 prog gEnv m0 os0 (gz_errorCoreSpec h userExt).spec.toSafeSpec.toTermSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl3 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl3 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  gzLookSpecTop9 h userExt hi I2 IS IT
    (fun m os gw hp sz hsz hs0 => gzLookMainObl2_of3 h (gzLookMainSigs_safe h userExt hi I2) (OS m os gw hp sz hsz hs0))
    (fun m os gw hp hb sz hsz hs0 => gzLookMainObl2_of3 h (gzLookMainSigs_term h userExt hi I2) (OT m os gw hp hb sz hsz hs0))

end Zlib.Proof
