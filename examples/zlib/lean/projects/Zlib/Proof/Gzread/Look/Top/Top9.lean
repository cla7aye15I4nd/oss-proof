import Zlib.Proof.Gzread.Look.Top.Top8
import Zlib.Proof.Gzread.Look.Drop5
import Zlib.Proof.Gzread.Look.Drop6

/-! # `gz_look`: the post-`gz_avail` code (magic header with `inflateReset`, raw copy) reduced to
per-program-point obligations (`Zlib.Proof.GzreadLookTop9`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Magic header found: `inflateReset(strm)` pre/post, then `how = GZIP; junk = 0; direct = 0; return 0`. -/
def GzLookResetObl (prog : Prog) (contracts : ContractEnv) (K : ContPost) (mm : Mem) (osm : OSState) (gz : BlockId) :
    Prop :=
  ∀ c, contracts "inflateReset" = some c →
    c.pre mm osm [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))] ∧
    ∀ rv m1 os1, c.post mm osm [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))] rv m1 os1 →
      ∃ vals1, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
        ∀ m4 vals4, StructAt prog.tags m4 gz 0 gzStateSchema true vals4 →
          vals4 = ((vals1.set "how" (.int .i32 (BitVec.ofInt 32 2))).set "junk" (.int .i32 (BitVec.ofInt 32 0))).set
            "direct" (.int .i32 (BitVec.ofInt 32 0)) →
          MemMutRange m1 m4 gz 64 76 →
          K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m4 os1

/-- The raw-copy branch, per program point (`memcpy`, `gz_room`, optional `gz_error`, tail). -/
def GzLookCopyH (prog : Prog) (cm cr c2 : CallContract) (K : ContPost) (m : Mem) (os : OSState) (gz ob : BlockId)
    (fvals : FieldVals) : Prop :=
  ∀ m1, StructAt prog.tags m1 gz 0 gzFileSchema true (fvals.set "next" (.ptr ob 0)) →
    MemMutRange m m1 gz 8 16 →
    ∃ (ib : BlockId) (io : Int64) (a : Nat),
      readField? prog.tags m1 (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
        "next_in" = some (.ptr ib io) ∧
      readField? prog.tags m1 (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
        "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧
      cm.pre m1 os [.ptr ob 0, .ptr ib io, .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 a))] ∧
      ∀ rv m2 os2, cm.post m1 os [.ptr ob 0, .ptr ib io,
          .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 a))] rv m2 os2 →
        readField? prog.tags m2 (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
          "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧
        cr.pre m2 os2 [.ptr gz 0, .int .u32 (BitVec.ofNat 32 a)] ∧
        ∀ rv' m3 os3, cr.post m2 os2 [.ptr gz 0, .int .u32 (BitVec.ofNat 32 a)] rv' m3 os3 →
          ∃ (r : BitVec 32) (fv : FieldVals), rv' = .int .u32 r ∧ StructAt prog.tags m3 gz 0 gzFileSchema true fv ∧
            ∀ m4, StructAt prog.tags m4 gz 0 gzFileSchema true (fv.set "have" (.int .u32 r)) →
              MemMutRange m3 m4 gz 0 4 →
              readField? prog.tags m4 (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
                "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧
              (r.toNat < (BitVec.ofNat 32 a).toNat →
                ∀ (hsz : gzLookOvfStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m4.nextBlock ≤ sb)
                  (base : UInt64),
                  c2.pre (allocAt m4 sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
                      (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os3
                    [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] ∧
                  ∀ rv'' m'' os'', c2.post (allocAt m4 sb hle (gzLookOvfStr.utf8ByteSize + 1) 1 .ro .global base
                      (fun i => .byte ((gzLookOvfStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os3
                      [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] rv'' m'' os'' →
                    GzLookCopyTailObl prog K m'' os'' gz) ∧
              (¬ r.toNat < (BitVec.ofNat 32 a).toNat → GzLookCopyTailObl prog K m4 os3 gz)

def GzLookCopyObl (prog : Prog) (contracts : ContractEnv) (K : ContPost) (m : Mem) (os : OSState) (gz : BlockId) :
    Prop :=
  ∀ cm cr c2, contracts "memcpy" = some cm → contracts "gz_room" = some cr → contracts "gz_error" = some c2 →
    ∃ vals fvals ob, StructAt prog.tags m gz 0 gzStateSchema true vals ∧ vals "out" = some (.ptr ob 0) ∧
      StructAt prog.tags m gz 0 gzFileSchema true fvals ∧ GzLookCopyH prog cm cr c2 K m os gz ob fvals

/-- After the main `gz_avail` (`r ≠ -1`, `avail_in ≠ 0`, `again = 0 ∨ avail_in ≥ 4`): next_in bytes,
the magic branch, the copy branch. -/
def GzLookHNObl (prog : Prog) (contracts : ContractEnv) (K : ContPost) (mm : Mem) (osm : OSState) (gz : BlockId) :
    Prop :=
  ∃ (a : Nat) (ib : BlockId) (io : Int64) (blk : Block) (bs : Fin 4 → BitVec 8),
    readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧ a < 2 ^ 32 ∧
    readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "next_in" = some (.ptr ib io) ∧
    mm.blocks ib = some blk ∧
    (3 < a → 0 ≤ io.toInt ∧ io.toInt + 4 ≤ blk.size ∧
      ∀ j : Fin 4, Sem.readVal prog.tags mm ib (Int64.ofInt (io.toInt + (j : Nat))) gzLookNextInEl =
        some (.int .u8 (bs j))) ∧
    (gzLookMagicCond a bs → GzLookResetObl prog contracts K mm osm gz) ∧
    (¬ gzLookMagicCond a bs → GzLookCopyObl prog contracts K mm osm gz)

/-- Callee signatures in a contract environment. -/
def GzLookMainSigs (contracts : ContractEnv) : Prop :=
  (∃ c, contracts "inflateReset" = some c) ∧ (∃ c, contracts "memcpy" = some c) ∧
  (∃ c, contracts "gz_room" = some c) ∧ (∃ c, contracts "gz_error" = some c) ∧
  (∀ c, contracts "inflateReset" = some c → c.sym = "inflateReset" ∧ c.retTy = .int .i32 ∧
    c.paramTys = Zlib.Inflate.inflateTU_fn_inflateReset.params.map (·.ty) ∧ c.variadic = false) ∧
  (∀ c, contracts "memcpy" = some c → c.sym = "memcpy" ∧ c.retTy = .ptr .void ∧
    c.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] ∧ c.variadic = false) ∧
  (∀ c, contracts "gz_room" = some c → c.sym = "gz_room" ∧ c.retTy = .int .u32 ∧
    c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty) ∧ c.variadic = false) ∧
  (∀ c, contracts "gz_error" = some c → c.sym = "gz_error" ∧ c.retTy = .void ∧
    c.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty) ∧ c.variadic = false)

theorem gzLook_HN_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {mm : Mem} {osm : OSState} {gz : BlockId}
    (S : GzLookMainSigs contracts) (O : GzLookHNObl prog contracts K mm osm gz) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } (gzLookBodyList.drop 5) := by
  obtain ⟨⟨c, hc⟩, ⟨cm, hcm⟩, ⟨cr, hcr⟩, ⟨c2, hc2⟩, SR, SM, SG, SE⟩ := S
  obtain ⟨a, ib, io, blk, bs, hav, ha, hni, hib, hbytes, OR, OC⟩ := O
  obtain ⟨hsym, hret, hpt, hva⟩ := SR c hc
  refine gzLook_drop5 h hc hsym hret hpt hva hav ha hni hib hbytes (fun hm => OR hm c hc) (fun hm => ?_)
  obtain ⟨vals, fvals, ob, hsat, hvo, hfs, H⟩ := OC hm cm cr c2 hcm hcr hc2
  obtain ⟨s1, r1, p1, v1⟩ := SM cm hcm
  obtain ⟨s2, r2, p2, v2⟩ := SG cr hcr
  obtain ⟨s3, r3, p3, v3⟩ := SE c2 hc2
  exact gzLook_drop6 h hcm s1 r1 p1 v1 hcr s2 r2 p2 v2 hc2 s3 r3 p3 v3 hsat hvo hfs H

def GzLookMainObl2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) (contracts : ContractEnv)
    (k : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  (∀ r m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∀ a, readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      GzLookHNObl prog contracts (gzLoadKBlk k 1) m' os' gz) ∧
  (∀ J : SymState → Prop, ∀ r m' os' a', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' →
      r.toInt ≠ -1 → readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a' → a' ≠ 0 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK { gzLoadKBlk k 1 with normal := J })
        (({ regs := gzLookRegs gz, stack := [], mem := m', os := os' } : SymState).exitBlock 2 0) (gzLookDJList.drop 1)) ∧
  (∀ J : SymState → Prop, ∀ j a, readIntField? prog.tags m (.ptr gz 0) "gz_state" "junk" = some j →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a → (j ≠ 0 ∨ a ≠ 0) →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK { gzLoadKBlk k 1 with normal := J })
        { regs := gzLookRegs gz, stack := [], mem := m, os := os } (gzLookDJList.drop 1))

theorem gzLookMainObl_of2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (S : GzLookMainSigs contracts) (O : GzLookMainObl2 prog gEnv m0 os0 strict contracts k m os gz) :
    GzLookMainObl prog gEnv m0 os0 strict contracts k m os gz :=
  ⟨fun r m' os' hpo hr a ha ha0 => gzLook_HN_of h S (O.1 r m' os' hpo hr a ha ha0), O.2.1, O.2.2⟩

theorem gzLookMainSigs_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0)) :
    GzLookMainSigs (gzLookSpecsC h userExt hi I2).toContracts :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
    fun c hc => by cases hc; exact ⟨hi.inflateReset.sym_eq, hi.inflateReset.retTy_eq, hi.inflateReset.paramTys_eq,
      hi.inflateReset.variadic_eq⟩,
    fun c hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩,
    fun c hc => by cases hc; exact ⟨(gzRoomSpec h userExt).sym_eq, (gzRoomSpec h userExt).retTy_eq,
      (gzRoomSpec h userExt).paramTys_eq, (gzRoomSpec h userExt).variadic_eq⟩,
    fun c hc => by cases hc; exact ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq,
      (gz_errorCoreSpec h userExt).paramTys_eq, (gz_errorCoreSpec h userExt).variadic_eq⟩⟩

theorem gzLookMainSigs_term {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0)) :
    GzLookMainSigs (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
    fun c hc => by cases hc; exact ⟨hi.inflateReset.sym_eq, hi.inflateReset.retTy_eq, hi.inflateReset.paramTys_eq,
      hi.inflateReset.variadic_eq⟩,
    fun c hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩,
    fun c hc => by cases hc; exact ⟨(gzRoomSpec h userExt).sym_eq, (gzRoomSpec h userExt).retTy_eq,
      (gzRoomSpec h userExt).paramTys_eq, (gzRoomSpec h userExt).variadic_eq⟩,
    fun c hc => by cases hc; exact ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq,
      (gz_errorCoreSpec h userExt).paramTys_eq, (gz_errorCoreSpec h userExt).variadic_eq⟩⟩

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzLookInitObl8` and
`GzLookMainObl2` (per-point: post-`gz_avail` bytes, `inflateReset` branch, raw-copy branch; HR2; HTAIL). -/
noncomputable def gzLookSpecTop9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl8 prog gEnv m0 os0 (gz_errorCoreSpec h userExt).spec.toSafeSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl8 prog gEnv m0 os0 (gz_errorCoreSpec h userExt).spec.toSafeSpec.toTermSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl2 prog gEnv m0 os0 false (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl2 prog gEnv m0 os0 true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0) :=
  gzLookSpecTop8 h userExt hi I2 IS IT
    (fun m os gw hp sz hsz hs0 => gzLookMainObl_of2 h (gzLookMainSigs_safe h userExt hi I2) (OS m os gw hp sz hsz hs0))
    (fun m os gw hp hb sz hsz hs0 => gzLookMainObl_of2 h (gzLookMainSigs_term h userExt hi I2) (OT m os gw hp hb sz hsz hs0))

end Zlib.Proof
