import Zlib.Proof.GzreadLookDJA
import Zlib.Proof.GzreadAvailOkInv

/-! # `gz_look` top-level assembly (`Zlib.Proof.GzreadLookTop`)

`gzLookSpecTop` has the type of the `gz_look` field of `FrozenGzreadSpecs`, with `gz_avail` given by
`gzAvailSpecClosed` and `gz_room` by `gzRoomSpec`.  The `size != 0` part is assembled from the
statement lemmas; what is left is named in `GzLookMainObl` and the `size = 0` VC. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Remaining `size != 0` obligations: the code after the main `if`s and the `direct == -1 || junk == 0` tail. -/
def GzLookMainObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) (contracts : ContractEnv)
    (k : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  (∀ r m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∀ a, readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
        { regs := gzLookRegs gz, stack := [], mem := m', os := os' } (gzLookBodyList.drop 5)) ∧
  (∀ J : SymState → Prop, ∀ r m' os' a', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' →
      r.toInt ≠ -1 → readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a' → a' ≠ 0 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK { gzLoadKBlk k 1 with normal := J })
        (({ regs := gzLookRegs gz, stack := [], mem := m', os := os' } : SymState).exitBlock 2 0) (gzLookDJList.drop 1)) ∧
  (∀ J : SymState → Prop, ∀ j a, readIntField? prog.tags m (.ptr gz 0) "gz_state" "junk" = some j →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a → (j ≠ 0 ∨ a ≠ 0) →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK { gzLoadKBlk k 1 with normal := J })
        { regs := gzLookRegs gz, stack := [], mem := m, os := os } (gzLookDJList.drop 1))

theorem gzLookMain_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {k : ContPost} {m : Mem} {os : OSState} {gw : GzWitness}
    {sz : Nat}
    (hc : contracts "gz_avail" = some c) (hsym : c.sym = "gz_avail") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_avail.params.map (·.ty)) (hva : c.variadic = false)
    (hpre_c : GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → c.pre m os [.ptr gw.gzBid 0])
    (hpost_c : ∀ m os args rv m' os', c.post m os args rv m' os' → FrozenGzAvailPostE prog gEnv m0 os0 m os args rv m' os')
    (hk : k.onReturn = fun rv m' os' => FrozenGzLookPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os')
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0)
    (O : GzLookMainObl prog gEnv m0 os0 strict contracts k m os gw.gzBid) :
    GzLookMainVC prog strict contracts gEnv k m os gw.gzBid := by
  obtain ⟨ON, OR2, OT⟩ := O
  unfold GzLookMainVC
  exact gzLook_main_dj h hp
    (fun J _ => gzLook_dj_post h hc hsym hret hpt hva hpre_c hpost_c hk hp hsz hs0 (OR2 J) (OT J))
    (fun _ => gzLook_mainAvail_post h hc hsym hret hpt hva hpre_c hpost_c hk hp hsz hs0 ON)

/-- `gz_look`'s callee environment with the closed `gz_avail` and `gz_room` specs. -/
noncomputable abbrev gzLookSpecsC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    {P2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) P2) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  gzLookSpecs h userExt hi I2 (gzAvailSpecClosed h userExt) (gzRoomSpec h userExt)

/-- `gz_look` with the type of the `gz_look` field, from the remaining named obligations. -/
noncomputable def gzLookSpecTop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    {P2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) P2)
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookRestVC prog false (gzLookSpecsC h userExt hi I2).toContracts gEnv
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookRestVC prog true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts gEnv
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl prog gEnv m0 os0 false (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl prog gEnv m0 os0 true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  let A := gzAvailSpecClosed h userExt
  gzLookSpec h userExt hi I2 A (gzRoomSpec h userExt)
    (gzLookBodyVC_of h _ IS
      (fun m os gw hp sz hsz hs0 => gzLookMain_of h (c := A.spec.toCallContract) rfl A.sym_eq A.retTy_eq
        A.paramTys_eq A.variadic_eq (fun hpa => by show A.spec.pre _ _ _; rw [A.pre_eq]; exact hpa)
        (fun _ _ _ _ _ _ hpo => A.post_eq ▸ hpo) rfl hp hsz hs0 (OS m os gw hp sz hsz hs0))
      IT
      (fun m os gw hp hb sz hsz hs0 => gzLookMain_of h (c := A.spec.toTermSpec.toCallContract) rfl A.sym_eq
        A.retTy_eq A.paramTys_eq A.variadic_eq
        (fun hpa => ⟨hb, by show A.spec.pre _ _ _; rw [A.pre_eq]; exact hpa⟩)
        (fun _ _ _ _ _ _ hpo => A.post_eq ▸ hpo) rfl hp hsz hs0 (OT m os gw hp hb sz hsz hs0)))

end Zlib.Proof
