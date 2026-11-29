import Zlib.Proof.GzreadLookTop5
import Zlib.Proof.GzreadLookInit2Pre

/-! # `gz_look`: narrowed top-level spec with the internal `inflateInit2_` precondition discharged
(`Zlib.Proof.GzreadLookTop6`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Locally corrected `inflateInit2_` post: on failure the caller-owned `z_stream` fields are unchanged
(all but `msg`, `zalloc`, `zfree`, `opaque`, `state`; `state` unchanged or `NULL`). -/
def GzrInflateInit2PostW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflateInit2Post prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ strmPtr rest r, args = strmPtr :: rest → ret = .int .i32 r → r.toInt ≠ 0 →
    (∀ fld, fld ∉ (["msg", "zalloc", "zfree", "opaque", "state"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld = readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    (readField? prog.tags m' strmPtr "z_stream_s" "state" = readField? prog.tags m strmPtr "z_stream_s" "state" ∨
      readField? prog.tags m' strmPtr "z_stream_s" "state" = some .null)

/-- The memory after the version literal for `inflateInit2_` is allocated. -/
abbrev gzLookVerMem (m5 : Mem) (hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit) (vb : BlockId)
    (hle : m5.nextBlock ≤ vb) (base : UInt64) : Mem :=
  allocAt m5 vb hle (gzLookVerStr.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((gzLookVerStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)

/-- The `inflateInit2_` call arguments. -/
abbrev gzLookInit2Args (prog : Prog) (gz vb : BlockId) : List Val :=
  [.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int))),
    .int .i32 (BitVec.ofInt IntKind.i32.bits 15 + BitVec.ofInt IntKind.i32.bits 16), .ptr vb 0,
    .int .i32 (BitVec.ofInt IntKind.i32.bits ((BitVec.ofNat IntKind.u64.bits
      (sizeofTy prog.tags (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")))).toNat : Int))]

/-- After `inflateInit2_` returns (internal frozen post): the failure block for `r ≠ 0`, the
continuation for `r = 0`. -/
def GzLookInit2Rest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) (contracts : ContractEnv)
    (K : ContPost) (m5 : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ (hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit) (vb : BlockId) (hle : m5.nextBlock ≤ vb) (base : UInt64)
    (r : BitVec 32) m' os', GzrInflateInit2PostW prog gEnv m0 os0 (gzLookVerMem m5 hsz vb hle base) os
      (gzLookInit2Args prog gz vb) (.int .i32 r) m' os' →
    (r.toInt ≠ 0 → vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' } gzLookInitFail) ∧
    (r.toInt = 0 → K.normal
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' })

/-- Remaining `size = 0` obligation, per program point after the stores. -/
def GzLookInitObl6 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) (contracts : ContractEnv)
    (k : ContPost) (J : SymState → Prop) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ wantN, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some wantN →
    ∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      ∀ m5, GzLookAfterStores prog.tags m4 gz (((FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN))).set "in" rv1).set "out" rv2)
        (BitVec.ofNat 32 wantN) m5 →
      GzLookInit2Rest prog gEnv m0 os0 strict contracts (gzLookBlkK { gzLoadKBlk k 1 with normal := J }) m5 os4 gz

theorem gzLookInitObl4_of6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv} {ci : CallContract} {k : ContPost} {J : SymState → Prop}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hpre : ∀ m' os' args, os' = os → InflateInit2Pre prog gEnv m0 os0 m' os' args → ci.pre m' os' args)
    (hpost : ∀ m' os' args rv m'' os'', ci.post m' os' args rv m'' os'' →
      GzrInflateInit2PostW prog gEnv m0 os0 m' os' args rv m'' os'')
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (O : GzLookInitObl6 prog gEnv m0 os0 strict contracts k J m os gw.gzBid) :
    GzLookInitObl4 prog gEnv strict contracts ci k J m os gw.gzBid := by
  intro wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 _ hS hsz vb hle base
  have hos4 : os4 = os := hA.1
  refine ⟨hpre _ _ _ hos4 (gzLook_init2Pre hp hA hS hsz vb hle base), fun rv m' os' hpo => ?_⟩
  have hpo' := hpost _ _ _ _ _ _ hpo
  obtain ⟨_, _, _, _, _, _, r, hargs, hret, _⟩ := hpo'.1.1
  subst hret
  exact ⟨r, rfl, O wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo'⟩

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzLookInitObl6`
(after `inflateInit2_` returns) and `GzLookMainObl`. -/
noncomputable def gzLookSpecTop6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl6 prog gEnv m0 os0 false (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        (gzLookAfterInit prog gEnv false (gzLookSpecsC h userExt hi I2).toContracts
          (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl6 prog gEnv m0 os0 true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        (gzLookAfterInit prog gEnv true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
          (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])) m os gw.gzBid)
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
  gzLookSpecTop5 h userExt hi I2
    (fun m os gw hp hs0 => gzLookInitObl4_of6
      (fun _ _ _ _ hp' => by show I2.spec.pre _ _ _; rw [I2.pre_eq]; exact hp')
      (fun _ _ _ _ _ _ hpo => I2.post_eq ▸ hpo) hp (IS m os gw hp hs0))
    (fun m os gw hp hb hs0 => gzLookInitObl4_of6
      (fun _ _ _ he hp' => ⟨by rw [he]; exact hb,
        by show I2.spec.pre _ _ _; rw [I2.pre_eq]; exact hp'⟩)
      (fun _ _ _ _ _ _ hpo => I2.post_eq ▸ hpo) hp (IT m os gw hp hb hs0))
    OS OT

end Zlib.Proof
